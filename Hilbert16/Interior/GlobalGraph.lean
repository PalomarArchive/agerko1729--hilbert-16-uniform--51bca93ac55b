module

public import Hilbert16.Curve
public import Mathlib.Analysis.Analytic.Uniqueness

@[expose] public section

/-!
# Analytic graphs over a one-dimensional projection

Suppose a continuous scalar projection is open and another map
locally factors analytically through the projection. Then it
factors analytically through the projection on a whole connected
component. Injectivity on the source is unnecessary.
-/

noncomputable section
open Filter Set Function
open scoped Topology
namespace Hilbert16.GlobalGraph

variable {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {t : X → ℝ} {u : X → E}

structure Sheet (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  I : Set ℝ
  op : IsOpen I
  intv : I.OrdConnected
  f : ℝ → E
  analytic : AnalyticOnNhd ℝ f I

def Sheet.atPoint (S : Sheet E) (t : X → ℝ) (u : X → E) (x : X) :=
  t x ∈ S.I ∧ u =ᶠ[𝓝 x] S.f ∘ t

def Related (t : X → ℝ) (u : X → E) (x y : X) :=
  ∃ S : Sheet E, S.atPoint t u x ∧ S.atPoint t u y

variable {x y z : X}

omit [CompleteSpace E] in
theorem Related.symm (h : Related t u x y) : Related t u y x := by
  obtain ⟨S,hx,hy⟩ := h
  exact ⟨S,hy,hx⟩

omit [CompleteSpace E] in
theorem Related.values (h : Related t u x y) (e : t x = t y) : u x = u y := by
  obtain ⟨S,hx,hy⟩ := h
  exact hx.2.self_of_nhds.trans ((congrArg S.f e).trans hy.2.self_of_nhds.symm)

omit [CompleteSpace E] in
theorem Related.trans (h : Related t u x y) (h' : Related t u y z)
    (hc : Continuous t) (ho : 𝓝 (t y) ≤ map t (𝓝 y)) : Related t u x z := by
  classical
  obtain ⟨S,hx,hy⟩ := h
  obtain ⟨T,hy',hz⟩ := h'
  have he : S.f =ᶠ[𝓝 (t y)] T.f := ho (hy.2.symm.trans hy'.2)
  have he' : EqOn S.f T.f (S.I ∩ T.I) :=
    (S.analytic.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
      (T.analytic.mono inter_subset_right) (S.intv.inter T.intv).isPreconnected ⟨hy.1,hy'.1⟩ he
  let f := fun a => if a ∈ S.I then S.f a else T.f a
  have hs {a} (ha : a ∈ S.I) : S.f =ᶠ[𝓝 a] f := by
    filter_upwards [S.op.eventually_mem ha] with b hb
    simp [f,hb]
  have ht {a} (ha : a ∈ T.I) : T.f =ᶠ[𝓝 a] f := by
    filter_upwards [T.op.eventually_mem ha] with b hb
    by_cases h : b ∈ S.I
    · simpa [f,h] using (he' ⟨h,hb⟩).symm
    simp [f,h]
  have hf : AnalyticOnNhd ℝ f (S.I ∪ T.I) := by
    rintro a (ha|ha)
    · exact (S.analytic a ha).congr (hs ha)
    exact (T.analytic a ha).congr (ht ha)
  let V : Sheet E := ⟨S.I ∪ T.I,S.op.union T.op,(IsPreconnected.union (t y) hy.1 hy'.1
    S.intv.isPreconnected T.intv.isPreconnected).ordConnected,f,hf⟩
  exact ⟨V,⟨Or.inl hx.1,hx.2.trans (hc.continuousAt.eventually (hs hx.1))⟩,
    ⟨Or.inr hz.1,hz.2.trans (hc.continuousAt.eventually (ht hz.1))⟩⟩

theorem near (hc : ContinuousAt t x) {f : ℝ → E} (hf : AnalyticAt ℝ f (t x))
    (h : u =ᶠ[𝓝 x] f ∘ t) : ∀ᶠ y in 𝓝 x, Related t u x y := by
  obtain ⟨r,hr,ha⟩ := Metric.mem_nhds_iff.mp hf.eventually_analyticAt
  let S : Sheet E := ⟨Metric.ball (t x) r,Metric.isOpen_ball,(convex_ball _ _).ordConnected,f,ha⟩
  filter_upwards [hc (Metric.ball_mem_nhds _ hr),eventually_eventually_nhds.mpr h] with y hy he
  exact ⟨S,⟨Metric.mem_ball_self hr,h⟩,hy,he⟩

theorem along [PreconnectedSpace X] (hc : Continuous t) (ho : ∀ x, 𝓝 (t x) ≤ map t (𝓝 x))
    (h : ∀ x, ∃ f : ℝ → E, AnalyticAt ℝ f (t x) ∧ u =ᶠ[𝓝 x] f ∘ t) (x y : X) : Related t u x y := by
  have he (a) : ∀ᶠ b in 𝓝 a, Related t u a b := by
    obtain ⟨f,hf,h⟩ := h a
    exact near hc.continuousAt hf h
  let S := {b | Related t u x b}
  have hS : IsClopen S := by
    constructor
    · apply isOpen_compl_iff.mp
      exact isOpen_iff_mem_nhds.mpr fun a ha =>
        (he a).mono fun b hb h' => ha (Related.trans h' hb.symm hc (ho b))
    exact isOpen_iff_mem_nhds.mpr fun a ha => (he a).mono fun b hb => Related.trans ha hb hc (ho a)
  have hxy : univ ⊆ S := isPreconnected_univ.subset_isClopen hS ⟨x,mem_univ _,(he x).self_of_nhds⟩
  exact hxy (mem_univ y)

theorem factor [PreconnectedSpace X] (hc : Continuous t) (ho : ∀ x, 𝓝 (t x) ≤ map t (𝓝 x))
    (h : ∀ x, ∃ f : ℝ → E, AnalyticAt ℝ f (t x) ∧ u =ᶠ[𝓝 x] f ∘ t) :
    ∃ S : Sheet E, S.I = range t ∧ ∀ x, u x = S.f (t x) := by
  classical
  let f := fun s => if h : s ∈ range t then u h.choose else 0
  have he (x) : u x = f (t x) := by
    have hx := mem_range_self (f := t) x
    rw [show f (t x) = u hx.choose from dite_eq_left hx]
    exact (along hc ho h x _).values hx.choose_spec.symm
  have hf : AnalyticOnNhd ℝ f (range t) := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨g,hg,hu⟩ := h x
    have he' : g =ᶠ[𝓝 (t x)] f := ho x (hu.mono fun y hy => hy.symm.trans (he y))
    exact hg.congr he'
  have hopen : IsOpen (range t) := (IsOpenMap.of_nhds_le ho).isOpen_range
  exact ⟨⟨range t,hopen,(isPreconnected_range hc).ordConnected,f,hf⟩,rfl,he⟩

end Hilbert16.GlobalGraph
