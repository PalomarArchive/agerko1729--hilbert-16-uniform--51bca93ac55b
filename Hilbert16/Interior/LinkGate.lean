module

public import Hilbert16.Flags.Intrinsic.Inputs
public import Hilbert16.Interior.LinkScaleRatio
public import Hilbert16.Interior.BridgeLog
public import Hilbert16.Insertion.ReadElementary

@[expose] public section

/-!
# A pair of reciprocal ratios in the determining equations

The lifted transfer is constant in the new arguments. Open inequalities
on these arguments let us recover both quotient scales at the samples.
-/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Links
open Bridge Elimination
variable (a : Atom) (v w : a.A.X →L[ℝ] ℝ)

abbrev guarded : Atom where
  A := Bridge.space (a.A.X × ℝ × ℝ)
  B := a.B
  box := {x | x.1 ∈ a.box ∧ 0 < x.2.1 ∧ |x.2.1*w x.1-v x.1| < 1 ∧
    0 < x.2.2 ∧ |x.2.2*v x.1-w x.1| < 1}
  openBox := by
    have H (g : a.A.X × ℝ × ℝ → ℝ) (h : Continuous g) (v w : a.A.X →L[ℝ] ℝ) :
        IsOpen {x | 0 < g x ∧ |g x*w x.1-v x.1| < 1} :=
      (isOpen_lt continuous_const h).inter (isOpen_lt
        ((h.mul (w.continuous.comp continuous_fst)).sub (v.continuous.comp continuous_fst)).abs continuous_const)
    have ht := (a.openBox.preimage continuous_fst).inter
      ((H _ continuous_snd.fst v w).inter (H _ continuous_snd.snd w v))
    simpa only [Set.inter_def,mem_preimage,mem_ofPred_eq,and_assoc] using ht
  f x := a.f x.1
  extension := by
    intro x hx
    have h : x.1 ∈ closure a.box := by
      refine closure_minimal (t := Prod.fst ⁻¹' closure a.box) ?_ (isClosed_closure.preimage continuous_fst) hx
      exact fun x h => subset_closure h.1
    exact (a.extension _ h).comp analyticAt_fst

def WithRatios := ∀ {n : ℕ} {z : ℕ → Fin n → ℝ} (C : Flagged z) (q : (Fin n → ℝ) →L[ℝ] a.A.X),
  (∀ᶠ i in atTop, q (z (C.σ i)) ∈ a.box) → Proxy C (v ∘ q) (w ∘ q) → Proxy C (w ∘ q) (v ∘ q) →
  ∀ l, Reads C (directions a.f l ∘ q ∘ C.back) Bridge.sourceRings

variable {a v w}

theorem WithRatios.channel (h : WithRatios a v w) : (guarded a v w).Channels Bridge.sourceRings := by
  intro n z C q hi l
  let P := ContinuousLinearMap.fst ℝ a.A.X (ℝ × ℝ)
  let Q := (ContinuousLinearMap.snd ℝ a.A.X (ℝ × ℝ)).comp q
  have hv : Proxy C (v ∘ P.comp q) (w ∘ P.comp q) :=
    ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).comp Q,hi.mono fun _ hh => ⟨hh.2.1.le,hh.2.2.1.le⟩⟩
  have hw : Proxy C (w ∘ P.comp q) (v ∘ P.comp q) :=
    ⟨(ContinuousLinearMap.snd ℝ ℝ ℝ).comp Q,hi.mono fun _ hh => ⟨hh.2.2.2.1.le,hh.2.2.2.2.le⟩⟩
  refine (h C (P.comp q) (hi.mono fun _ hh => hh.1) hv hw (l.map P)).congr ?_
  filter_upwards [inside C q hi] with x hx
  exact (directions_pull P l (x := q (C.back x)) (a.analytic _ hx.1)).symm

theorem WithRatios.code (h : WithRatios a v w) (hp : ∀ x ∈ a.box, 0 < v x ∧ 0 < w x) :
    Code {b | b.Channels Bridge.sourceRings} a.box a.f := by
  have hv : Code {b | b.Channels Bridge.sourceRings} a.box v := Code.linear v
  have hw : Code {b | b.Channels Bridge.sourceRings} a.box w := Code.linear w
  have hf := (Code.linear (ContinuousLinearMap.id ℝ a.A.X)).pair
    ((hv.div hw (fun x hx => (hp x hx).2.ne')).pair (hw.div hv (fun x hx => (hp x hx).1.ne')))
  refine (Code.atom (T := {b | b.Channels Bridge.sourceRings}) (a := guarded a v w) (.transfer h.channel)).comp hf ?_
  intro x hx
  obtain ⟨hs,ht⟩ := hp x hx
  refine ⟨hx,div_pos hs ht,?_,div_pos ht hs,?_⟩
  · change |v x/w x*w x-v x| < 1
    rw [div_mul_cancel₀ _ ht.ne',sub_self,abs_zero]; exact zero_lt_one
  change |w x/v x*v x-w x| < 1
  rw [div_mul_cancel₀ _ hs.ne',sub_self,abs_zero]; exact zero_lt_one

end Hilbert16.Interior.Links
