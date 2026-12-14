module

public import Hilbert16.Interior.KnownAnalytic
public import Hilbert16.Interior.BiTerm

@[expose] public section

/-! # Physical monomial profiles and chart graphs are compactly encodable -/

noncomputable section
open Set
namespace Hilbert16.Projection
open Interior.Base

variable {α β E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype ι] {s : α → Set E} {x : α → E → ℝ} {ε : ℝ}

namespace Known
variable (h : Known s x) (p : α → β) (A : Label β ι ε)

include h
theorem clock : Known s (fun a y => A.clock (p a) (x a y)) := by
  have hc := parameter h.domain (fun a => A.center (p a))
  unfold Label.clock side
  cases A.direction
  · exact hc.sub h
  exact h.sub hc

theorem radius (hp : ∀ a y, y ∈ s a → 0 ≤ x a y) (T : Radius β) :
    Known s (fun a y => T.eval (p a) (x a y)) :=
  (parameter h.domain (fun a => T.scale (p a))).mul (h.rpow hp T.weight)

theorem term (hp : ∀ a y, y ∈ s a → 0 ≤ x a y) (r : α → ℝ) (T : Term β) :
    Known s (fun a y => T.eval (p a) (r a) (x a y)) :=
  (parameter h.domain (fun a => T.coefficient (p a) (r a))).cmul (h.rpow hp T.weight).ofReal

variable (hr : ∀ a y, y ∈ s a → x a y ∈ A.region (p a))
include hr

theorem bare (i : ι) : Known s (fun a y => A.bare (p a) (x a y) i) :=
  (h.clock p A).term p (fun a y h => (hr a y h).1.le) (A.center ∘ p) (A.chart.lead i)

theorem unit : Known s (fun a y => A.unit (p a) (x a y)) := by
  have ht : Known s (fun a y => A.chart.args (p a) (A.center (p a)) (A.clock (p a) (x a y))) :=
    pi h.domain fun i => (h.clock p A).term p (fun a y h => (hr a y h).1.le) (A.center ∘ p) (A.chart.input i)
  exact ht.compose (polydisc A.chart.pos A.chart.analytic) (fun a y h =>
    Metric.ball_subset_ball (half_le_self A.chart.pos.le) (hr a y h).2)

theorem run (i : ι) : Known s (fun a y => A.run (p a) (x a y) i) :=
  (h.bare p A hr i).cmul ((h.unit p A hr).clm (ContinuousLinearMap.proj i : (ι → ℂ) →L[ℝ] ℂ))

end Known

namespace Encoded

omit [FiniteDimensional ℝ E] in
theorem cases {s : α → Set E} (index : α → ι)
    (h : ∀ i, Encoded (fun a : {a // index a = i} => s a.val)) : Encoded s := by
  classical
  have H (i) : Encoded (fun a => if index a = i then s a else ∅) := by
    by_cases he : ∃ a, index a = i
    swap
    · push Not at he
      simpa [he] using (empty (α := α) (E := E))
    obtain ⟨b,hb⟩ := he
    let f := fun a => if h : index a = i then (⟨a,h⟩ : {a // index a = i}) else ⟨b,hb⟩
    have hv := (Decision.parameter ((h i).reparam f) (fun a => index a = i)).yes
    convert hv using 1
    ext a x
    by_cases he : index a = i <;> simp [he,f,whereAt]
  convert all H using 1
  ext a x
  simp

omit [FiniteDimensional ℝ E] in
theorem choose {t : ι → α → Set E} (h : ∀ i, Encoded (t i)) (k : α → ι) :
    Encoded (fun a => t (k a) a) := by
  refine cases k fun i => ?_
  convert (h i).reparam (fun a : {a // k a = i} => a.val) using 1
  funext a
  rw [a.property]

end Encoded
end Hilbert16.Projection

