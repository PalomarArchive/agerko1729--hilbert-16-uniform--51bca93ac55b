module

public import Hilbert16.Flags.ReadImplicit

@[expose] public section

/-!
# Pulling regular expressions to new coordinates

The scale identities can include bounded analytic corrections.
The ambient neighborhood condition tracks the local identities
in the chart. It follows from the slice condition for exhaustive
free inputs whenever the map is locally continuous.
-/

noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace Hilbert16.Elimination
variable {B D : Box}

theorem Box.nearby_map {f : D.X × D.Y → B.X × B.Y} (ht : Tendsto f D.ranges B.ranges)
    (hc : ∀ᶠ q in D.ranges, ContinuousAt f q) : Tendsto f D.nearby B.nearby := by
  refine tendsto_def.mpr fun s hs => eventually_bind.mpr ?_
  filter_upwards [ht.eventually (eventually_bind.mp hs),hc] with q hq ha
  exact ha.eventually hq

theorem Box.Change.approaches (R : B.Change D) (he : D.free = Filter.map D.x atTop)
    (hc : ∀ᶠ q in D.ranges, ContinuousAt R.map q) : Tendsto R.map D.nearby B.nearby := by
  refine nearby_map ?_ hc
  rw [ranges,he,prod_map_left,tendsto_map'_iff]
  exact R.large

namespace Scales
open Flags Flags.Generated
variable {m n : ℕ} {V : Scales D m} {W : Scales B n} {R : D.X × D.Y → B.X × B.Y}

def corrected (V : Scales D m) : Submodule ℝ D.Scalar where
  carrier := {f | ∃ a : Exponent m, V.AnalyticRead (f + V.charge a)}
  zero_mem' := by
    refine ⟨0,?_⟩
    rw [charge_zero,zero_add]
    exact V.read_const 0
  add_mem' := by
    rintro f g ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨a+b,?_⟩
    rw [charge_add,add_add_add_comm]
    exact ha.add hb
  smul_mem' := by
    rintro c f ⟨a,ha⟩
    refine ⟨toLex (c • ofLex a),?_⟩
    have he : V.charge (toLex (c • ofLex a)) = c • V.charge a := by
      change (∑ i, (c * ofLex a i) • V.Z i) = c • ∑ i, ofLex a i • V.Z i
      rw [Finset.smul_sum]
      simp only [smul_smul]
    rw [he,← smul_add]
    exact (V.read_const c).mul ha

theorem forms_le_corrected : V.forms ≤ V.corrected := by
  rintro f ⟨a,L,c,he⟩
  refine ⟨a,(V.read_ordinary ((L.analyticAt _).add (analyticAt_const (v := c)))).congr ?_⟩
  exact .of_forall fun q => by simp only [Pi.add_apply,he]; ring

theorem AnalyticRead.corrected {f : D.Scalar} (hf : V.AnalyticRead f) : f ∈ V.corrected := by
  refine ⟨0,?_⟩
  simpa using hf

theorem corrected_exp {f : D.Scalar} (hf : f ∈ V.corrected) :
    ∃ a, V.AnalyticRead (V.normalize a (Real.exp ∘ f)) ∧ V.Regular (Real.exp ∘ f) := by
  obtain ⟨a,ha⟩ := hf
  have ht : V.AnalyticRead (V.normalize a (Real.exp ∘ f)) := by
    refine (ha.map (p := Real.exp) (fun _ => analyticAt_id.rexp)).congr (.of_forall fun q => ?_)
    simp [normalize,monomial,Real.exp_add,Real.exp_neg]
  exact ⟨a,ht,((V.regular_monomial a).mul ht.regular).congr
    (.of_forall fun q => mul_div_cancel₀ _ (V.pos _ q).ne')⟩

structure Pull (W : Scales B n) (V : Scales D m) (R : D.X × D.Y → B.X × B.Y) : Prop where
  ambient : Tendsto R D.nearby B.nearby
  ordinary : V.AnalyticRead (Prod.snd ∘ R)
  scales : ∀ i, W.Z i ∘ R ∈ V.corrected

namespace Pull
variable (H : Pull W V R) (hW : W.Analytic) (hV : V.Analytic)
include H

theorem charge (a : Exponent n) : W.charge a ∘ R ∈ V.corrected := by
  have he : W.charge a ∘ R = ∑ i, ofLex a i • (W.Z i ∘ R) := by
    ext q
    simp only [Scales.charge,comp_apply,Finset.sum_apply,Pi.smul_apply]
  rw [he]
  exact V.corrected.sum_mem fun i _ => V.corrected.smul_mem _ (H.scales i)

theorem monomial (a : Exponent n) : V.Regular (W.monomial a ∘ R) :=
  (corrected_exp (V.corrected.neg_mem (H.charge a))).choose_spec.2

include hW hV

theorem args {I : Type} [Fintype I] {s : I → Exponent n} (hs : ∀ i, 0 < s i) :
    V.AnalyticRead (W.args s ∘ R) := by
  have ht := ((W.args_limit hW hs).comp H.ambient).mono_left D.ranges_le_nearby
  have h (i) : V.AnalyticRead (W.monomial (s i) ∘ R) := by
    refine (H.monomial _).read hV (Box.bounded_of_limit (c := 0) ?_)
    exact tendsto_pi_nhds.mp ht.snd_nhds i
  exact H.ordinary.prod (AnalyticRead.pi h)

theorem read {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : B.X × B.Y → E} (hf : W.AnalyticRead f) : V.AnalyticRead (f ∘ R) := by
  obtain ⟨I,hI,s,F,hs,hf,he⟩ := hf
  have ht := ((W.args_limit hW hs).comp H.ambient).mono_left D.ranges_le_nearby
  exact ((H.args hW hV hs).comp hV ht hf).congr (H.ambient.eventually he)

theorem regular {f : B.Scalar} (hf : W.Regular f) : V.Regular (f ∘ R) := by
  obtain ⟨P,I,hP,hI,A,F,hF,he⟩ := hf
  have ht (p) := (H.monomial (A.shift p)).mul (H.read hW hV (W.read_args A.pos (hF p))).regular
  refine (Regular.sum Finset.univ (fun p _ => ht p)).congr ?_
  filter_upwards [H.ambient.eventually he] with q hq
  simpa only [Finset.sum_apply,comp_apply,Pi.mul_apply,generated_eq_sum] using hq

theorem corrected {f : B.Scalar} (hf : f ∈ W.corrected) : f ∘ R ∈ V.corrected := by
  obtain ⟨a,ha⟩ := hf
  have hh := V.corrected.sub_mem (H.read hW hV ha).corrected (H.charge a)
  change f ∘ R + W.charge a ∘ R - W.charge a ∘ R ∈ V.corrected at hh
  rwa [add_sub_cancel_right] at hh

theorem compose {C : Box} {k : ℕ} {U : Scales C k} {S : B.X × B.Y → C.X × C.Y}
    (hs : Pull U W S) : Pull U V (S ∘ R) :=
  ⟨hs.ambient.comp H.ambient,H.read hW hV hs.ordinary,fun i => H.corrected hW hV (hs.scales i)⟩

end Pull
end Scales
end Hilbert16.Elimination
