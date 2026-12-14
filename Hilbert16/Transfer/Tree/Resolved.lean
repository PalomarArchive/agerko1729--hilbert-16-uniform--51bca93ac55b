module

public import Hilbert16.Transfer.Tree.Lateral
public import Hilbert16.Transfer.Tree.Probe

@[expose] public section

/-! A legal tree with verified band estimates decides the
small-or-leading dichotomy at all ordinary targets. Reality of
the leading coefficient follows from the normalized limit. -/

noncomputable section

namespace Hilbert16.Elimination.Flagged

open Set Filter Topology Flags Layout Transfer

variable {ι : Type} [Fintype ι] {x : ℕ → ι → ℝ} (C : Flagged x)
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
  {ξ : C.box.Y → Y} {bg : Fin (C.n+1) → Y → ℂ} {J : Set C.box.Y}
  {D : Tree C.n Y (C.n+1)} {g : C.box.Scalar} {A : ℝ} {y : C.box.Y}

variable {C} (h : C.Reading ξ bg J D g)
include h

omit [IsScalarTower ℝ ℂ Y] in
theorem Reading.identical (hn : D.Null (ξ '' J)) (hy : y ∈ J) :
    g =ᶠ[C.box.free ×ˢ 𝓝 y] 0 := by
  obtain ⟨A,B,T,K,hf,hh,hi,_,hv,hs,_⟩ := h.probe hy 0
  have ht := hf.zero_roots h.tree.legal hi hh hn _ hv hs
  rw [C.input_filter]
  change ∀ᶠ w in C.sample y, g (C.input w) = 0
  exact ht.mono fun _ h => h.value

omit [IsScalarTower ℝ ℂ Y] in
theorem Reading.normalized {v : Exponent (C.n+1)} {f : Y → ℂ} {d : ℕ}
    (hf : Tree.First (ξ '' J) D v f d) (hy : y ∈ J) (ha : ContinuousAt f (ξ y)) :
    (f (ξ y)).im = 0 ∧ Tendsto (C.weights.normalize v g) (C.box.free ×ˢ 𝓝 y) (𝓝 (f (ξ y)).re) := by
  obtain ⟨A,B,T,K,hf',_,hi,ht,hv,hs,hc⟩ := h.probe hy d
  let R := T.bands (C.coordsAt ξ) (ξ '' J) D
  have hm := (T.match_bands D (ξ '' J) (C.coordsAt ξ)).root
  have hl := (hf' T hi).leaf h.tree.legal hi.subset hi.band ht ha hf
  have hr := (hf' T hi).regular
  rw [← hm] at hr hv
  obtain ⟨_,hu⟩ := hl.limit (hf'.expands h.tree.legal hi) (Eventually.of_forall fun _ => trivial) hr
    (fun _ => 0) hs
  have hv' : Tendsto (fun w => (C.weights.normalize v g (C.input w):ℂ)) (C.sample y) (𝓝 (f (ξ y))) := by
    refine hu.congr' ?_
    filter_upwards [hv,hs,hc] with w hv hs hc
    change (R w).band [] 0 = _ at hv
    change T.factors (Moving.coefficients v) _ (w,((0:ℝ):ℂ)) * (R w).band [] _ = _
    rw [T.factors_match _ _ ((T.back _ _).le.trans hs) hc,Complex.ofReal_zero,hv]
    simp [Scales.normalize,div_eq_mul_inv,mul_comm]
  have ha := Complex.continuous_im.continuousAt.tendsto.comp hv'
  have hb := Complex.continuous_re.continuousAt.tendsto.comp hv'
  refine ⟨tendsto_nhds_unique ha tendsto_const_nhds,?_⟩
  rw [C.input_filter,tendsto_map'_iff]
  exact hb

omit [IsScalarTower ℝ ℂ Y] in
theorem Reading.diagonal (v : Exponent (C.n+1)) (f : Bool → Y → ℂ) (d : ℕ)
    (hf : Tree.Lead (ξ '' J) D v f d) (ha : ∀ σ,AnalyticOnNhd ℂ (f σ) (ξ '' J)) :
    EqOn (f false) (f true) (ξ '' J) := by
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨A,B,T,K,hf',_,hi,ht,_,hs,_⟩ := h.probe hy d
  have hl := (hf' T hi).lateral_leaf h.tree.legal hi.subset hi.band ht
    (fun σ => (ha σ _ (mem_image_of_mem _ hy)).continuousAt) hf
  have hr := (hf' T hi).regular
  rw [← (T.match_bands D (ξ '' J) (C.coordsAt ξ)).root] at hr
  exact (hl.limit (hf'.expands h.tree.legal hi) (Eventually.of_forall fun _ => trivial) hr
    (fun _ => 0) hs).1.symm

theorem Reading.resolved : C.box.Resolved g := by
  by_cases hn : D.Null (ξ '' J)
  · left
    filter_upwards [h.isOpen.mem_nhds h.mem] with y hy
    exact tendsto_const_nhds.congr' (h.identical hn hy).symm
  obtain ⟨v,f,d,hf,ha,_,⟨y,hy,rfl⟩,hne⟩ := h.tree.legal.first hn h.diagonal
  let a := fun y => (f (ξ y)).re
  have hh : AnalyticOnNhd ℝ a J := fun y hy =>
    (Complex.reCLM.analyticAt _).comp (((ha _ (mem_image_of_mem _ hy)).restrictScalars (𝕜 := ℝ)).comp (h.analytic _ hy))
  have ht y (hy : y ∈ J) := h.normalized hf hy (ha _ (mem_image_of_mem _ hy)).continuousAt
  have hb : ¬ a =ᶠ[𝓝 C.box.b] 0 := by
    intro hz
    have he := hh.eqOn_zero_of_preconnected_of_eventuallyEq_zero h.conn h.mem hz hy
    exact hne (Complex.ext he (ht _ hy).1)
  right
  refine ⟨C.weights.leading v g a (hh _ h.mem) hb ?_⟩
  filter_upwards [h.isOpen.mem_nhds h.mem] with y hy
  exact (ht _ hy).2

end Hilbert16.Elimination.Flagged
