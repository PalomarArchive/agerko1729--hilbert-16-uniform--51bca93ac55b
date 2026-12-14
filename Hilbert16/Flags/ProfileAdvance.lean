module

public import Hilbert16.Flags.ProfileEquation

@[expose] public section

/-! Regular implicit extension preserves all finite orders
of the analytic approximations to the solved profile. -/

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


theorem Healthy.advance (hp : P.Healthy bg H) (h : Active H bg c)
    (hf : samples L i z t bg (D.centralBranch (i.val+1)).root S m)
    (hz : ∀ᶠ a in m,(D.centralBranch (i.val+1)).root (z a) = 0)
    (hi : ∀ᶠ a in m,IsUnit (ds 𝓚 (𝒛 a))) (he : ExpBound m (𝓜).V (Ring.inverse ∘ ds 𝓚 ∘ 𝒛)) :
    (P.step v D).Healthy bg H := by
  let R := (P.step v D).restore L bg (i.val+1)
  have hk : (𝓜).Live 𝒛 (fun _ => 𝓚) := hp.equation h hf v
  let V := fun (a : β) (g : X → ℂ) => g ((𝒙) a) = 0 ∧ ContinuousAt g ((𝒙) a) ∧
    (∀ᶠ x in 𝓝 ((𝒙) a),𝓚 (x,g x) = 0) ∧ R =ᶠ[𝓝 ((𝒙) a)] fun x => 𝓡 (shift v x (g x))
  have hh : ∀ᶠ a in m,(P.step v D).Section L bg (i.val+1) ((𝒙) a) (z a).2 R ∧ ∃ g,V a g := by
    filter_upwards [hp.localRoot,(hk.exp 1).regular,hp.zero (v:=v) h hf hz,hi] with a ha hb hc hd
    exact ha.lift hb hc hd
  let g := fun a => Classical.epsilon (V a)
  have hg : ∀ᶠ a in m,V a (g a) := hh.mono fun _ h => Classical.epsilon_spec h.2
  have hu : 𝒛 =ᶠ[m] Reexpansion.read (Reexpansion.graph g) (𝒙) :=
    hg.mono fun _ h => Prod.ext rfl h.1.symm
  have hs : (𝓜).Live (𝒙) g := by
    refine (hk.shift hu).implicit (hg.mono fun _ h => ⟨h.2.1,h.2.2.1⟩) ?_ ?_ ?_
    · filter_upwards [hg,hi] with a ha hb;rw [ha.1];exact hb
    · refine he.of_le ?_
      filter_upwards [hg] with a ha;rw [ha.1];rfl
    exact (ExpBound.const H.large (0:ℂ)).of_le (hg.mono fun _ h => (congrArg norm h.1).le)
  have ha : (𝓜).Live (𝒙) (fun _ => id) := Masks.Live.linear (ContinuousLinearMap.id ℂ X) (bounded_input h)
  refine ⟨hh.mono fun _ h => h.1,?_⟩
  exact (((hp.perturb h v).shift hu).comp (ha.prod hs)).congr (hg.mono fun _ h => h.2.2.2.symm)

end Profile
end Hilbert16.Flags.Layout
