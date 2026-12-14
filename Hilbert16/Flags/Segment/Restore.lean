module

public import Hilbert16.Flags.Segment.Tracks
public import Hilbert16.Flags.Segment.Contact
public import Hilbert16.Flags.EchoPrices

@[expose] public section

/-! The motion of ordinary variables restores the dependent
scales as germs, including in a neighbourhood of both sides. -/

noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Moving
open TargetFamily Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β}
  {f : Frame α} {n d k : ℕ} {M B A p U C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β × ℂ → Gaussian.Request ι d} {i : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {drift : Option ℝ} {T : L.Moving m A B U p drift}
  {P X : L.TargetFamily (T.points 0 (T.zone i)) B (Y:=ι→ℂ)}
local notation "ℛ" => T.points 0 (T.zone i)

variable {g : β × ℂ → Point n (ι→ℂ)}

structure Restores (T : L.Moving m A B U p drift) (bg : Fin (n+1) → (ι→ℂ) → ℂ)
    (i : Fin (n+1)) (g : β × ℂ → Point n (ι→ℂ)) : Prop where
  expression : ∀ᶠ x in T.points 0 (T.zone i),∀ᶠ z in 𝓝 x.2,
    g (x.1,z) = L.jointPoint bg (T.a x.1) (z,(g (x.1,z)).2)
  smooth : ∀ k,T.Smooth 0 (T.zone i) (fun x => (g x).2 k)
  bound : ∀ k,∃ C : ℝ,∀ᶠ x in T.points 0 (T.zone i),‖fderiv ℝ (fun z => (g (x.1,z)).2 k) x.2‖ ≤ C
  defect : ∀ k,T.Costs i 0 (T.zone i) (delta (fun x => (g x).2 k))
  cover : ∀ᶠ x in T.points 0 (T.zone i),L.WeightCover i (g x) (T.point (Prod.snd ∘ g) x)

def independentCurve (T : L.Moving m A B U p drift) (i : Fin (n+1))
    (g : β × ℂ → Point n (ι→ℂ)) (x : β × ℂ) (t : ℂ) : Point n (ι→ℂ) := by
  classical
  exact (fun j => if j ≤ i ∧ ¬L.dep j then T.Z j (x.1,t) else (lowerPoint i (g x)).1 j,(g (x.1,t)).2)

open Response
omit [Fintype ι] in
lemma Restores.independent (h : T.Restores bg i g) : ∀ᶠ x in ℛ,
    T.independentCurve i g x x.2 = lowerPoint i (g x) ∧
    ∀ᶠ z in 𝓝 x.2,L.Balanced bg (g (x.1,z)) ∧
      reset L i bg (T.independentCurve i g x z) = lowerPoint i (g (x.1,z)) := by
  classical
  filter_upwards [h.expression] with x he
  have hy : ∀ᶠ z in 𝓝 x.2,L.Balanced bg (g (x.1,z)) ∧
      ∀ j ≤ i,¬L.dep j → (T.independentCurve i g x z).1 j = (g (x.1,z)).1 j := by
    filter_upwards [he] with z hz
    refine ⟨?_,fun j hj hi => ?_⟩
    · rw [hz];exact L.joint_balanced _ _ _
    simp only [independentCurve,ite_eq_left (And.intro hj hi)]
    rw [hz]
    exact congrArg Complex.exp (L.free_path_independent _ _ _ _ hi)
  refine ⟨Prod.ext (funext fun j => ?_) rfl,hy.mono fun z hz => ⟨hz.1,?_⟩⟩
  · by_cases hj : j ≤ i ∧ ¬L.dep j
    · exact (hy.self_of_nhds.2 j hj.1 hj.2).trans (ite_eq_left hj.1).symm
    exact ite_eq_right hj
  rw [reset,comp_apply,L.lower_rebuild hz.2 rfl,hz.1.fixed]

end Hilbert16.Flags.Layout.Moving
