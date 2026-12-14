module

public import Hilbert16.Flags.ProfileControl
public import Hilbert16.Flags.Intrinsic.SightRestriction

@[expose] public section

/-! Recovering derivative bounds on paths represented by active samples. -/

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


variable {C : L.Register bg y} {a : β → Point n (ι→ℂ)} {t : β→ℂ} {δ : ℝ} {ξ : L.Sight bg y i}
local notation "σ" => (fun x => (a x,t x))

def Seen (C : L.Register bg y) (i : Fin (n+1)) (a : β→X) (t : β→ℂ) (m : Filter β) :=
  ∃ ξ ∈ C.active i,∀ᶠ δ in 𝓝[>] (0:ℝ),map (fun x => (a x,t x)) m ≤ ξ.inputs δ

theorem Seen.congr {a' : β → X} (h : Seen C i a t m) (ha : a =ᶠ[m] a') : Seen C i a' t m := by
  have he : σ =ᶠ[m] (fun x => (a' x,t x)) := ha.mono fun x h => Prod.ext h rfl
  unfold Seen at h ⊢
  rwa [← map_congr he]

theorem inspected_at (h : map σ m ≤ ξ.inputs δ)
    (H : Site L i ξ.point ξ.place (ξ.region δ)) (hh : Active H bg (lift y))
    (hg : P.Guarded L bg i ξ.point ξ.place (ξ.region δ)) :
    (∃ J : Site L i a t m,Active J bg (lift y)) ∧ P.Guarded L bg i a t m := by
  have transfer (Q : X → ℂ → Prop) (hq : ∀ᶠ x in ξ.region δ,Q (ξ.point x) (ξ.place x)) :
      ∀ᶠ x in m,Q (a x) (t x) := h (show {x | Q x.1 x.2} ∈ ξ.inputs δ from hq)
  let J : Site L i a t m := ⟨fun _ hs => transfer (fun z u => 1+(z.1 i).re+costHeight i u ∈ _) (H.large hs),
    fun K => transfer (fun z u => L.Compensation i z 1 (jetPrice i z u K)) (H.cover K)⟩
  refine ⟨⟨J,transfer (fun z _ => L.Balanced bg z) hh.exacts,?_,fun S hs => transfer (fun z _ => z.2 ∈ S) (hh.base hs),hh.analytic⟩,?_⟩
  · intro j hj
    obtain ⟨K,hK⟩ := hh.scales j hj
    exact ⟨K,transfer (fun z u => ‖z.1 j‖ ≤ Real.exp (K*(1+(z.1 i).re+costHeight i u))) hK⟩
  refine Each.mono hg ?_
  rintro Q v D ⟨⟨F,hF⟩,j,W,hW⟩
  refine ⟨⟨F,fun N => ?_⟩,j,W,transfer (fun z _ => Q.slope L bg v D i z ∈ safe W) hW⟩
  obtain ⟨r,hr,K,hK⟩ := hF N
  exact ⟨r,hr,K,transfer (fun z u => L.FrozenAt bg i (D.centralBranch (i.val+1)).root F N r (jetPrice i z u K) z) hK⟩

theorem Seen.inspect (h : Seen C i a t m) (hp : P.Safety C) (hv : P.Limited C v) :
    (∃ J : Site L i a t m,Active J bg (lift y)) ∧ P.Guarded L bg i a t m ∧
      ∃ K ≥ (0:ℝ),∀ᶠ x in m,‖P.speed L bg i v (a x)‖ ≤ K := by
  obtain ⟨ξ,hξ,h⟩ := h
  obtain ⟨K,hK,hv⟩ := hv
  obtain ⟨δ,h,⟨J,hJ⟩,hs,ht⟩ := (h.and (ξ.site.and ((hp.guarded hξ).and (hv i ξ hξ)))).exists
  obtain ⟨ha,hg⟩ := inspected_at h J hJ hs
  exact ⟨ha,hg,K,hK,h (show {x | ‖P.speed L bg i v x.1‖ ≤ K} ∈ ξ.inputs δ from ht)⟩

end Profile
end Hilbert16.Flags.Layout
