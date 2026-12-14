module

public import Hilbert16.Interior.LinkLogProxy

@[expose] public section

/-! # Releasing two logarithmic coordinates by exponential equations -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Links
open Bridge Elimination
variable (a : Atom) (v w : a.A.X →L[ℝ] ℝ)

abbrev marked : Atom where
  A := Bridge.space (a.A.X × ℝ × ℝ)
  B := a.B
  box := {x | x.1 ∈ a.box ∧ |Real.exp x.2.1-v x.1| < 1 ∧ |Real.exp x.2.2-w x.1| < 1}
  openBox := (a.openBox.preimage continuous_fst).inter
    ((isOpen_lt ((Real.continuous_exp.comp continuous_snd.fst).sub (v.continuous.comp continuous_fst)).abs continuous_const).inter
    (isOpen_lt ((Real.continuous_exp.comp continuous_snd.snd).sub (w.continuous.comp continuous_fst)).abs continuous_const))
  f x := a.f x.1
  extension := by
    intro x hx
    have h : x.1 ∈ closure a.box := by
      refine closure_minimal (t := Prod.fst ⁻¹' closure a.box) ?_ (isClosed_closure.preimage continuous_fst) hx
      exact fun x h => subset_closure h.1
    exact (a.extension _ h).comp analyticAt_fst

def WithLogs := ∀ {n : ℕ} {z : ℕ → Fin n → ℝ} (C : Flagged z) (q : (Fin n → ℝ) →L[ℝ] a.A.X),
  (∀ᶠ i in atTop, q (z (C.σ i)) ∈ a.box) → Proxy C (v ∘ q) (w ∘ q) →
  Logged C (v ∘ q) → Logged C (w ∘ q) →
  ∀ l, Reads C (directions a.f l ∘ q ∘ C.back) Bridge.sourceRings

variable {a v w}
theorem WithLogs.code (h : WithLogs a v w) (hp : ∀ x ∈ a.box, 0 < v x ∧ 0 < w x) :
    Code {b | b.Channels Bridge.sourceRings} a.box a.f := by
  let P := ContinuousLinearMap.fst ℝ a.A.X (ℝ × ℝ)
  have he : WithRatios (marked a v w) (v.comp P) (w.comp P) := by
    intro n z C q hi hv _ l
    let Q := (ContinuousLinearMap.snd ℝ a.A.X (ℝ × ℝ)).comp q
    have ht : Logged C (v ∘ P.comp q) :=
      ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).comp Q,hi.mono fun _ hh => hh.2.1.le⟩
    have hw : Logged C (w ∘ P.comp q) :=
      ⟨(ContinuousLinearMap.snd ℝ ℝ ℝ).comp Q,hi.mono fun _ hh => hh.2.2.le⟩
    refine (h C (P.comp q) (hi.mono fun _ hh => hh.1) hv ht hw (l.map P)).congr ?_
    filter_upwards [inside C q hi] with x hx
    exact (directions_pull P l (x := q (C.back x)) (a.analytic _ hx.1)).symm
  have hv : Code {b | b.Channels Bridge.sourceRings} a.box v := Code.linear v
  have hw : Code {b | b.Channels Bridge.sourceRings} a.box w := Code.linear w
  have hf := (Code.linear (ContinuousLinearMap.id ℝ a.A.X)).pair
    ((hv.log (fun x hx => (hp x hx).1)).pair (hw.log (fun x hx => (hp x hx).2)))
  refine (he.code fun _ hx => hp _ hx.1).comp hf ?_
  intro x hx
  change x ∈ a.box ∧ |Real.exp (Real.log (v x))-v x| < 1 ∧ |Real.exp (Real.log (w x))-w x| < 1
  simp only [Real.exp_log (hp x hx).1,Real.exp_log (hp x hx).2,sub_self,abs_zero]
  exact ⟨hx,zero_lt_one,zero_lt_one⟩

end Hilbert16.Interior.Links

