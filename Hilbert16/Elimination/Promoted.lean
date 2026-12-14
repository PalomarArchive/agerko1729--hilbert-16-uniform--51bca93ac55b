module

public import Hilbert16.Elimination.Monomial
public import Hilbert16.Elimination.PowerApprox

@[expose] public section

/-!
# Bounded and dominant lifts on the actual chart (§8.89)

The forward map is fixed. The independent arguments of the
old chart are retained on the free slices. In the dominant
branch only the normalized mass and the transverse ratio
are needed for the new unit.
-/

noncomputable section
open Set Function Filter Topology
namespace Hilbert16.Elimination.Box.Axis.Calibrated

variable {B D : Box} {A : B.Axis} {F : B.Scalar} {m : ℕ} {C : A.Contacts F m}
  (R : Calibrated C D)

def inputs := R.forward ∘ D.slice

structure Range : Prop where
  dim : D.dim ≤ B.dim
  fixed : ∀ᶠ q in D.slices, (R.inputs q).1.1 = B.x (R.σ q.1)
  param : Tendsto (fun q => (R.inputs q).1.2) D.slices (𝓝 A.b)
  height : Tendsto (fun q => (R.inputs q).2) D.slices (𝓝 0)

variable {R}

theorem Range.large (h : R.Range) : Tendsto R.inputs D.slices (A.rest.ranges ×ˢ 𝓝 0) := by
  have he := ((B.hx.comp R.inc.tendsto_atTop).comp
    (show Tendsto Prod.fst D.slices atTop from tendsto_fst)).congr' (h.fixed.mono fun _ he => he.symm)
  exact (he.prodMk h.param).prodMk h.height

def Range.change (h : R.Range) : B.Change D where
  σ := R.σ
  inc := R.inc
  dim := h.dim
  map := R.project
  hit := R.lift.hit
  cont := R.lift.cont
  fixed := h.fixed
  unique := by
    filter_upwards [R.anchor,R.continuous,R.unique] with i hi hc hu
    filter_upwards [hc.eventually (C.chart.box.openSet.eventually_mem hi.1),hu] with q hq hu he
    exact hu (C.chart.injOn hq hi.1 (A.injective he))
  ordinary := by
    have ht := C.chart.limit.comp h.large
    have he : Tendsto (C.chart.restore ∘ R.inputs) D.slices (A.rest.ranges ×ˢ 𝓝 A.t) :=
      (tendsto_fst.comp h.large).prodMk ht
    exact tendsto_snd.comp (A.put_limit.comp he)

theorem same (R : Calibrated C D) : D.SameZeros R.field (F ∘ R.project) :=
  R.lift.germ.mono fun _ hi => hi.mono fun _ he => he.1

theorem atHits (R : Calibrated C D) : ∀ᶠ i in atTop,
    F (B.atHit (R.σ i)) = R.width (D.atHit i)^m * R.field (D.atHit i) := by
  filter_upwards [R.anchor,R.unit] with i hi hu
  rw [← hi.2,field,mul_div_cancel₀ _ (pow_ne_zero _ hu.self_of_nhds)]

theorem stable_dominant (h : R.Range) {v : ℝ} (hv : v ≠ 0)
    (hw : Tendsto (fun q => (R.inputs q).2 / R.width (D.slice q)) D.slices (𝓝 v))
    (hm : Tendsto (fun q => C.H (R.inputs q).1 / R.width (D.slice q)^(2*m.factorial)) D.slices (𝓝 0)) :
    D.Stable R.field := by
  let T := C.along (tendsto_fst.comp h.large) (C.chart.limit.comp h.large)
  have he : Tendsto (fun q => T.w q / R.width (D.slice q)) D.slices (𝓝 v) := by
    refine hw.congr' ?_
    filter_upwards [h.large.eventually C.chart.large] with q hq
    exact congrArg (· / R.width (D.slice q)) (C.chart.apply_restore hq).symm
  exact ⟨T.principal v,T.principal_nonzero hv,T.dominant he hm⟩

variable {S : Chart} {R' : Calibrated C S.box}

theorem _root_.Hilbert16.Elimination.Chart.Unit.nonzero {f : S.Scalar} {a : Flags.Exponent S.n} (h : S.Unit f a) :
    ∀ᶠ q in S.box.slices, f (S.box.slice q) ≠ 0 := by
  obtain ⟨c,hc,ht⟩ := h
  exact (ht.eventually_ne hc).mono fun _ hn => (div_ne_zero_iff.mp hn).1

theorem factor (hw : S.Monomial R'.width) :
    (R'.width^m * R'.field) ∘ S.box.slice =ᶠ[S.box.slices] F ∘ R'.project ∘ S.box.slice := by
  obtain ⟨a,ha⟩ := hw
  filter_upwards [Chart.Unit.nonzero ha] with q hq
  exact mul_div_cancel₀ _ (pow_ne_zero _ hq)

theorem promoted (h : R'.Range) (hw : S.Monomial R'.width) {v : ℝ} (hv : v ≠ 0)
    (ht : Tendsto (fun q => (R'.inputs q).2 / R'.width (S.box.slice q)) S.box.slices (𝓝 v))
    (hm : Tendsto (fun q => C.H (R'.inputs q).1 / R'.width (S.box.slice q)^(2*m.factorial))
      S.box.slices (𝓝 0)) : S.Monomial (F ∘ R'.project) :=
  ((hw.pow m).mul (Chart.monomial_of_stable (B := S) (stable_dominant h hv ht hm))).congr (factor hw)

end Hilbert16.Elimination.Box.Axis.Calibrated
