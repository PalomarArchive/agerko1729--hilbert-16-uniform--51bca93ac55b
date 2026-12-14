module

public import Hilbert16.Transfer.Slow.Model

@[expose] public section

/-! The quantitative hypotheses of the stable model are local.
Joint analyticity along the slow segment and zero limiting input suffice. -/

noncomputable section

namespace Hilbert16.Transfer.Slow

open Set Filter Topology Metric ODE
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

lemma compact_margin {X : Type*} [PseudoMetricSpace X] {S : Set X} {P : X → Prop}
    (hS : IsCompact S) (h : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, P y) :
    ∃ d > (0:ℝ), ∀ x ∈ S, ∀ y, dist y x ≤ d → P y := by
  obtain ⟨d,hd,h'⟩ := hS.exists_cthickening_subset_open (isOpen_interior (s := {y | P y}))
    (fun x hx => mem_interior_iff_mem_nhds.mpr (h x hx))
  exact ⟨d,hd,fun x hx y hy => interior_subset (h' (mem_cthickening_of_dist_le y x d S hx hy))⟩

lemma slope_lip {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    {f : P × ℂ → ℂ} {p : P} {R M : ℝ}
    (h : ∀ z, ‖z‖ ≤ R → AnalyticAt ℂ f (p,z) ∧ ‖slope f (p,z)‖ ≤ M)
    {z w : ℂ} (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) : ‖f (p,z)-f (p,w)‖ ≤ M*‖z-w‖ := by
  refine (convex_closedBall (0:ℂ) R).norm_image_sub_le_of_norm_deriv_le
    (fun _ ht => (slope_deriv (h _ (mem_closedBall_zero_iff.mp ht)).1).differentiableAt)
    (fun t ht => ?_) (mem_closedBall_zero_iff.mpr hw) (mem_closedBall_zero_iff.mpr hz)
  obtain ⟨hv,he⟩ := h _ (mem_closedBall_zero_iff.mp ht)
  rwa [(slope_deriv hv).deriv]

theorem exists_data {y₀ : Y} {g : Phase (Y × ℂ) → ℂ} {a : Y × ℂ → ℂ}
    (hg : ∀ t : Time, AnalyticAt ℂ g (((y₀,0),clock t),0))
    (ha : AnalyticAt ℂ a (y₀,0)) (ha₀ : a (y₀,0) = 0) :
    ∃ d : ℝ, 0 < d ∧ ∃ D : Data (ball y₀ d), D.L.field = g ∧ D.L.initial = a := by
  let sp := fun t : Time => ((((y₀,0),clock t),0) : Phase (Y × ℂ))
  have hc : IsCompact (range sp) := isCompact_range ((continuous_const.prodMk clock.continuous).prodMk continuous_const)
  let N := fun u => ‖g u‖ + ‖slope g u‖ + ‖slope (slope g) u‖
  have hv (u) (h : AnalyticAt ℂ g u) : ContinuousAt N u :=
    (h.continuousAt.norm.add (slope_hol h).continuousAt.norm).add (slope_hol (slope_hol h)).continuousAt.norm
  have hj (u) (hu : u ∈ range sp) : AnalyticAt ℂ g u := by obtain ⟨t,rfl⟩ := hu; exact hg t
  obtain ⟨m,hm⟩ := hc.exists_bound_of_continuousOn (fun u hu => (hv u (hj u hu)).continuousWithinAt)
  let M := |m| + 1
  have kp : 0 < M := by unfold M; positivity
  have ht (u) (hu : u ∈ range sp) : ∀ᶠ w in 𝓝 u, AnalyticAt ℂ g w ∧ N w ≤ M := by
    have he : N u < M := by unfold M; linarith [le_abs_self m,(le_abs_self _).trans (hm u hu)]
    exact (hj u hu).eventually_analyticAt.and (((hv u (hj u hu)).eventually_lt continuousAt_const he).mono (fun _ h => h.le))
  obtain ⟨R,hR,h⟩ := compact_margin hc ht
  let r := R/(1+4*Real.exp (2*M))
  have hr : 0 < r := by unfold r; positivity
  let L : Law (Y × ℂ) := {
    initial := a, step := Prod.snd, field := g, radius := R, size := M, width := min R 1, small := r
    wpos := lt_min hR one_pos, wle := min_le_right _ _, spos := hr, mpos := kp.le
    radius_le := by unfold r; apply le_of_eq; field_simp }
  have hb : ‖a (y₀,0)‖ < r := by simpa [ha₀] using hr
  obtain ⟨e,he,h₀⟩ := Metric.eventually_nhds_iff.mp
    (ha.eventually_analyticAt.and (ha.continuousAt.norm.eventually_lt continuousAt_const hb))
  let d := min R (e/2)
  have hd : 0 < d := lt_min hR (half_pos he)
  let C := max L.cost d⁻¹
  have hgood (y : Y) (hy : y ∈ ball y₀ d) (w : ℂ) (hw : C*‖w‖ ≤ 1) : L.Valid (y,w) := by
    have hw' : ‖w‖ ≤ d := by
      have hk := (mul_le_mul_of_nonneg_right (le_max_right L.cost d⁻¹) (norm_nonneg w)).trans hw
      rwa [← div_eq_inv_mul,div_le_one hd] at hk
    have hu : dist (y,w) (y₀,0) ≤ d := by rw [Prod.dist_eq,dist_zero_right]; exact max_le hy.le hw'
    have ha' := h₀ (hu.trans_lt ((min_le_right _ _).trans_lt (half_lt_self he)))
    have h' (s : ℂ) (hs : s ∈ tube L.width) (z : ℂ) (hz : ‖z‖ ≤ R) :
        AnalyticAt ℂ g (((y,w),s),z) ∧ ‖g (((y,w),s),z)‖ ≤ M ∧
          ‖slope g (((y,w),s),z)‖ ≤ M ∧ ‖slope (slope g) (((y,w),s),z)‖ ≤ M := by
      obtain ⟨t,ht⟩ := mem_iUnion.mp hs
      have hv' : dist (((y,w),s),z) (sp t) ≤ R := by
        unfold sp
        rw [Prod.dist_eq,Prod.dist_eq,dist_zero_right]
        exact max_le (max_le (hu.trans (min_le_left _ _)) (ht.le.trans (min_le_left _ _))) hz
      obtain ⟨hg',hn⟩ := h _ (mem_range_self t) _ hv'
      have h₁ := norm_nonneg (g (((y,w),s),z))
      have h₂ := norm_nonneg (slope g (((y,w),s),z))
      have h₃ := norm_nonneg (slope (slope g) (((y,w),s),z))
      unfold N at hn
      exact ⟨hg',by linarith,by linarith,by linarith⟩
    refine ⟨fun hs hz => (h' _ hs _ hz).1,analyticAt_snd,ha'.1,ha'.2.le,
      fun hs hz => (h' _ hs _ hz).2.1,fun hs hz => (h' _ hs _ hz).2.2.1,?_,?_⟩
    · exact fun hs hz hw => slope_lip (fun _ hv => ⟨(h' _ hs _ hv).1,(h' _ hs _ hv).2.2.1⟩) hz hw
    exact fun hs hz hw => slope_lip (fun _ hv => ⟨slope_hol (h' _ hs _ hv).1,(h' _ hs _ hv).2.2.2⟩) hz hw
  exact ⟨d,hd,⟨isOpen_ball,L,C,le_max_left _ _,rfl,hgood⟩,rfl,rfl⟩

end Hilbert16.Transfer.Slow

