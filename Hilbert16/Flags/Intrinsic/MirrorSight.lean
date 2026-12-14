module

public import Hilbert16.Flags.Intrinsic.MirrorRegister
public import Hilbert16.Flags.Intrinsic.MirrorFreeze
public import Hilbert16.Flags.Intrinsic.SightRestriction

@[expose] public section

/-! Raw mirror containment for sights, with the freedom to
enlarge the angular region or to restrict the sampling filter. -/

noncomputable section
open Function Filter Set Topology
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
  {F : Point n (ι→ℂ) → ℂ} {i : Fin (n+1)}

namespace Sight
variable (P Q : L.Sight bg y i)

def mirrored (δ : ℝ) := map (fun x => (star (P.point x),conj (P.place x))) (P.region δ)

def Reflected := ∀ S ∈ 𝓝[>] (0:ℝ),∀ᶠ δ in 𝓝[>] (0:ℝ),∃ ε ∈ S,P.mirrored δ ≤ Q.inputs ε

variable {P Q}
lemma Reflected.of_mono (h : ∀ᶠ δ in 𝓝[>] (0:ℝ),P.mirrored δ ≤ Q.inputs δ) : P.Reflected Q := by
  intro S hs
  filter_upwards [hs,h] with δ hs h
  exact ⟨δ,hs,h⟩

theorem Reflected.tests (h : P.Reflected Q) (hf : Q.Tests F)
    (hs : ∀ᶠ u in 𝓝 (lift y),∀ j,L.dep j → bg j (star u)=star (bg j u)) :
    P.Tests (star ∘ F ∘ star) := by
  filter_upwards [h _ hf,P.site] with δ hd hH
  obtain ⟨ε,⟨S,hS⟩,he⟩ := hd
  obtain ⟨H,hH⟩ := hH
  refine ⟨S.reflect,fun N => ?_⟩
  obtain ⟨r,hr,C,hC⟩ := hS N
  let U := {v : Point n (ι→ℂ) × ℂ | L.FrozenAt bg i F S N r (jetPrice i v.1 v.2 C) v.1}
  have ht : ∀ᶠ x in P.region δ,L.FrozenAt bg i F S N r (jetPrice i (star (P.point x)) (conj (P.place x)) C)
      (star (P.point x)) := he (show U ∈ Q.inputs ε from hC)
  refine ⟨r,hr,C,?_⟩
  filter_upwards [ht,hH.base.eventually (eventually_eventually_nhds.mpr hs)] with x hx hu
  rw [jetPrice_star] at hx
  exact hx.reflect hu

end Sight

variable {C : L.Register bg y}
theorem Register.Mirrored.of_raw
    (hs : ∀ᶠ u in 𝓝 (lift y),∀ j,L.dep j → bg j (star u)=star (bg j u))
    (ha : ∀ i,∀ s ∈ C.active i,∃ p ∈ C.active i,s.Reflected p)
    (he : ∀ q,∀ j ∈ C.edge q,∃ p ∈ C.edge q,j.reflect.Refines p)
    (hj : ∀ j ∈ C.edge 0,∀ᶠ x in j.l,((j.after x).1 0).im ≠ 0) : C.Mirrored := by
  refine ⟨?_,he,?_⟩
  · intro q F hF
    refine C.fields_iff.mpr fun i hi s hs' => ?_
    obtain ⟨p,hp,hr⟩ := ha i s hs'
    exact hr.tests (C.fields_iff.mp hF i hi p hp) hs
  intro q j h
  by_cases hq : q = 0
  · subst q; exact (hj j h).mono fun _ h _ => h
  exact .of_forall fun _ h => (hq h).elim

end Hilbert16.Flags.Layout
