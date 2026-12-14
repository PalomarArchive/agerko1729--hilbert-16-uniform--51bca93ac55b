module

public import Hilbert16.Flags.ProfileHealth

@[expose] public section

/-! The new scalar equation inherits the cutoff estimates
from the previous local graph and the sampled row. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "X" => Point n (ι → ℂ)
local notation "Ω" => Point n (ι → ℂ) → ℂ
open scoped Classical
namespace Profile
variable {P : Profile n ι} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
    {q : ℕ} {u : Point n (ι→ℂ)} {b : ι→ℂ} {s : Point n (ι→ℂ) → (ι→ℂ)}

open Implicit
variable {z : β → Point n (ι→ℂ)} {t : β → ℂ} {H : Site L i z t m}
    {c : ι→ℂ} {S : RowFormula n (ι→ℂ)}
local notation "𝒙" => lowerPoint i ∘ z
local notation "𝒛" => (fun a => ((𝒙) a,(0:ℂ)))
local notation "𝓜" => H.masks
local notation "𝓡" => P.restore L bg (i.val+1)
local notation "𝓚" => pivot L bg (i.val+1) D v 𝓡


variable {F : Point n (ι→ℂ) → ℂ}

theorem Healthy.equation (hp : P.Healthy bg H) (h : Active H bg c)
    (hf : samples L i z t bg F S m) (v : Y) :
    (𝓜).Live 𝒛 (fun _ p => F (point L bg p.1 (𝓡 (shift v p.1 p.2)))) := by
  let E := (ContinuousLinearMap.fst ℂ (Fin (n+1) → ℂ) Y).comp (ContinuousLinearMap.fst ℂ X ℂ)
  have he : (𝓜).Live 𝒛 (fun _ => E) := Masks.Live.linear E
    ((bounded_input h).of_le (.of_forall fun a => norm_fst_le ((𝒙) a)))
  let B' := fun p : X × ℂ => (p.1.1,𝓡 (shift v p.1 p.2))
  have hb : (𝓜).Live 𝒛 (fun _ => B') := he.prod (hp.perturb h v)
  let A' := reset L i bg ∘ B'
  have hb' : 𝒙 =ᶠ[m] B' ∘ 𝒛 := by
    filter_upwards [hp.localRoot] with a ha
    change lowerPoint i (z a) = ((lowerPoint i (z a)).1,𝓡 (shift v (lowerPoint i (z a)) 0))
    rw [show shift v (lowerPoint i (z a)) 0 = lowerPoint i (z a) by simp [shift],ha.base]
    rfl
  have ha' : 𝒙 =ᶠ[m] A' ∘ 𝒛 := by
    filter_upwards [h.exacts,hb'] with a hx he
    exact (reset_here hx).symm.trans (congrArg (reset L i bg) he)
  have hm : (𝓜).Live (B' ∘ 𝒛) (fun _ => reset L i bg) := ⟨_,h.reset.shift hb'⟩
  have ha : (𝓜).Live 𝒛 (fun _ => A') := hm.comp (f:=fun _ => B') (x:=𝒛) hb
  obtain ⟨hl,hr⟩ := H.equivalent.mp hf
  have hu : (𝓜).Live (A' ∘ 𝒛) (fun _ => S.live) := ⟨_,hl.shift ha'⟩
  refine (hu.comp (f:=fun _ => A') (x:=𝒛) ha).congr ?_
  filter_upwards [ha',hr,(ha.exp 0).regular] with a he hr hc
  change lowerPoint i (z a) = A' (𝒛 a) at he
  rw [he] at hr
  filter_upwards [hc.continuousAt.eventually hr] with p he
  exact (he _ (L.rebuild_balanced _ _) rfl).symm

theorem Healthy.zero (hp : P.Healthy bg H) (h : Active H bg c)
    (hf : samples L i z t bg (D.centralBranch (i.val+1)).root S m)
    (hz : ∀ᶠ a in m,(D.centralBranch (i.val+1)).root (z a) = 0) :
    ∀ᶠ a in m,𝓚 (𝒛 a) = 0 := by
  filter_upwards [hp.localRoot,h.exacts,(H.equivalent.mp hf).2,hz] with a ha hx hr hz
  have he := hr.self_of_nhds
  unfold pivot
  rw [show shift v ((𝒛 a).1) ((𝒛 a).2) = lowerPoint i (z a) by simp [shift],ha.base]
  exact (he _ (L.rebuild_balanced _ _) (reset_here hx)).trans ((he _ hx rfl).symm.trans hz)

end Profile
end Hilbert16.Flags.Layout
