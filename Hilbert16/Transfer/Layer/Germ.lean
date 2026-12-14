module

public import Hilbert16.Transfer.Layer.Model

@[expose] public section

/-! The regular model's smallness and Lipschitz hypotheses follow
locally at zero amplitudes from analytic germ conditions. -/

noncomputable section

namespace Hilbert16.Transfer.Layer

open Set Filter Topology Metric ODE
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

def spine (y : Y) : Set (Phase (Param Y)) :=
  ((({y} ×ˢ closedBall 0 2) ×ˢ {0}) ×ˢ range clock) ×ˢ (closedBall 0 2 ×ˢ closedBall 0 2)

omit [NormedSpace ℂ Y] in
lemma compact_spine (y : Y) : IsCompact (spine y) :=
  (((isCompact_singleton.prod (isCompact_closedBall _ _)).prod isCompact_singleton).prod
    (isCompact_range clock.continuous)).prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))

omit [NormedSpace ℂ Y] in
lemma near_spine {y₀ : Y} {p : Param Y} {r : ℝ} (hy : dist p.1.1 y₀ ≤ r) (hv : ‖p.1.2‖ ≤ 2)
    (hw : ‖p.2‖ ≤ r) {s a b : ℂ} (hs : s ∈ Slow.tube r) (ht : Good a b) :
    ∃ x ∈ spine y₀, dist ((p,s),a,b) x ≤ r := by
  obtain ⟨t,ht'⟩ := mem_iUnion.mp hs
  refine ⟨((((y₀,p.1.2),0),clock t),a,b),
    ⟨⟨⟨⟨rfl,mem_closedBall_zero_iff.mpr hv⟩,rfl⟩,mem_range_self _⟩,
      mem_closedBall_zero_iff.mpr ht.lhs.le,mem_closedBall_zero_iff.mpr ht.rhs.le⟩,?_⟩
  have hr := (norm_nonneg _).trans hw
  simp only [Prod.dist_eq,dist_self,dist_zero_right,max_le_iff]
  exact ⟨⟨⟨⟨hy,hr⟩,hw⟩,ht'.le⟩,hr⟩

def origin (x : Phase (Param Y) × ℂ) : Phase (Param Y) × ℂ := ((x.1.1,0,0),x.2)

structure Germ (y₀ : Y) (W : Phase (Param Y) × ℂ → ℂ) (input : Param Y → ℂ) : Prop where
  initial : ∀ x ∈ spine y₀, AnalyticAt ℂ input x.1.1 ∧ input x.1.1 = 0
  hol : ∀ x ∈ spine y₀, AnalyticAt ℂ W (x,0)
  value : ∀ x ∈ spine y₀, W (x,0) = 0
  slope : ∀ x ∈ spine y₀, ODE.slope W (x,0) = 0
  vanishes : ∀ x ∈ spine y₀, ∀ᶠ w in 𝓝 (x,0), W (origin w) = 0

variable {y₀ : Y} {W : Phase (Param Y) × ℂ → ℂ} {input : Param Y → ℂ} (h : Germ y₀ W input)
include h

lemma Germ.margins : ∃ R > (0:ℝ), ∃ r > (0:ℝ), r ≤ 1 ∧ ∀ x ∈ spine y₀,
    ∀ u, dist u x ≤ r → AnalyticAt ℂ input u.1.1 ∧ ‖input u.1.1‖ ≤ R/4 ∧ ‖W (u,0)‖ ≤ R/400 ∧
      ∀ z, ‖z‖ ≤ R → AnalyticAt ℂ W (u,z) ∧ ‖ODE.slope W (u,z)‖ ≤ 1/400 ∧ W (origin (u,z)) = 0 := by
  have hc : IsCompact (spine y₀ ×ˢ {(0:ℂ)}) := (compact_spine _).prod isCompact_singleton
  have hj (u) (hu : u ∈ spine y₀ ×ˢ {(0:ℂ)}) : ∀ᶠ w in 𝓝 u,
      AnalyticAt ℂ W w ∧ ‖ODE.slope W w‖ ≤ 1/400 ∧ W (origin w) = 0 := by
    rcases u with ⟨x,z⟩
    obtain ⟨hx,rfl⟩ := hu
    have he := h.hol x hx
    have hs : ‖ODE.slope W (x,0)‖ < 1/400 := by rw [h.slope x hx]; norm_num
    exact he.eventually_analyticAt.and
      ((((slope_hol he).continuousAt.norm.eventually_lt continuousAt_const hs).mono (fun _ h => h.le)).and (h.vanishes _ hx))
  obtain ⟨R,hR,hgood⟩ := Slow.compact_margin hc hj
  have hi (x) (hx : x ∈ spine y₀) : ∀ᶠ u in 𝓝 x,
      AnalyticAt ℂ input u.1.1 ∧ ‖input u.1.1‖ ≤ R/4 ∧ ‖W (u,0)‖ ≤ R/400 := by
    obtain ⟨ha,h₀⟩ := h.initial x hx
    have hk : ContinuousAt (fun u : Phase (Param Y) => u.1.1) x := continuousAt_fst.fst
    have hv : ContinuousAt (fun u => W (u,0)) x :=
      (h.hol _ hx).continuousAt.comp_of_eq (continuousAt_id.prodMk continuousAt_const) rfl
    filter_upwards [hk.eventually ha.eventually_analyticAt,
      (ha.continuousAt.comp_of_eq hk rfl).norm.eventually_lt continuousAt_const (by simp [h₀,hR] : ‖input x.1.1‖ < R/4),
      hv.norm.eventually_lt continuousAt_const (by simp [h.value x hx,hR] : ‖W (x,0)‖ < R/400)]
      with u hu ha hb using ⟨hu,ha.le,hb.le⟩
  obtain ⟨r,hr,ht⟩ := Slow.compact_margin (compact_spine _) hi
  refine ⟨R,hR,min (min r R) 1,lt_min (lt_min hr hR) one_pos,min_le_right _ _,fun x hx u hu => ?_⟩
  have hu' := hu.trans (min_le_left _ _)
  obtain ⟨ha,hb,hc⟩ := ht _ hx _ (hu'.trans (min_le_left _ _))
  exact ⟨ha,hb,hc,fun z hz => hgood (x,0) ⟨hx,rfl⟩ (u,z) (by
    rw [Prod.dist_eq,dist_zero_right]; exact max_le (hu'.trans (min_le_right _ _)) hz)⟩

theorem Germ.exists_data :
    ∃ d > (0:ℝ), ∃ D : Data (ball y₀ d), D.L.field = W ∧ D.L.input = input := by
  obtain ⟨R,hR,r,hr,hr',hm⟩ := h.margins
  let L : Law (Param Y) := ⟨input,Prod.snd,fun p => p.1.2,W,r,R,hr,hr',hR⟩
  let C := max L.cost (2/r)
  have hi (p : Param Y) (hy : dist p.1.1 y₀ ≤ r) (hv : ‖p.1.2‖ ≤ 2) (hw : ‖p.2‖ ≤ r) : L.Valid p := by
    have hz : Good 0 0 := .unit (by norm_num) (by norm_num)
    have hg {s a b} (hs : s ∈ Slow.tube r) (ht : Good a b) :
        AnalyticAt ℂ input p ∧ ‖input p‖ ≤ R/4 ∧ ‖W (((p,s),a,b),0)‖ ≤ R/400 ∧
        ∀ z, ‖z‖ ≤ R → AnalyticAt ℂ W (((p,s),a,b),z) ∧ ‖ODE.slope W (((p,s),a,b),z)‖ ≤ 1/400 ∧
          W (((p,s),0,0),z)=0 := by
      obtain ⟨x,hx,he⟩ := near_spine hy hv hw hs ht
      exact hm _ hx _ he
    have hl {s a b z w} (hs : s ∈ Slow.tube r) (ht : Good a b) (h₁ : ‖z‖ ≤ R) (h₂ : ‖w‖ ≤ R) :
        ‖W (((p,s),a,b),z)-W (((p,s),a,b),w)‖ ≤ (1/400)*‖z-w‖ :=
      Slow.slope_lip (fun z hz => ⟨((hg hs ht).2.2.2 z hz).1,((hg hs ht).2.2.2 z hz).2.1⟩) h₁ h₂
    have h₀ := hg (Slow.tube_zero hr) hz
    refine ⟨h₀.1,analyticAt_snd,analyticAt_snd.comp analyticAt_fst,h₀.2.1,hv,
      fun hs ht he => ((hg hs ht).2.2.2 _ he).1,?_,fun hs he => ((hg hs hz).2.2.2 _ he).2.2,?_⟩
    · intro s a b z hs ht he
      have hk := hl hs ht he (w := 0) (by simpa using hR.le)
      rw [sub_zero] at hk
      change ‖z‖ ≤ R at he
      change ‖W _‖ ≤ R/200
      linarith [(hg hs ht).2.2.1,norm_sub_norm_le (W (((p,s),a,b),z)) (W (((p,s),a,b),0))]
    intro s a b z w hs ht h₁ h₂
    exact (hl hs ht h₁ h₂).trans (by linarith [norm_nonneg (z-w)])
  have ht (u) (hu : u ∈ ext (ball y₀ r)) (w : ℂ) (hw : C*‖w‖ ≤ 1) : ∀ᶠ p in 𝓝 (u,w), L.Valid p := by
    have hv : ‖u.2‖ < 2 := (mem_closedBall_zero_iff.mp hu.2).trans_lt (by norm_num)
    have hw' : ‖w‖ < r := by
      have hk := (mul_le_mul_of_nonneg_right (le_max_right L.cost (2/r)) (norm_nonneg w)).trans hw
      rw [div_mul_eq_mul_div,div_le_one hr] at hk
      linarith
    filter_upwards [continuousAt_fst.fst.eventually (isOpen_ball.eventually_mem hu.1),
      continuousAt_fst.snd.norm.eventually_lt continuousAt_const hv,
      continuousAt_snd.norm.eventually_lt continuousAt_const hw'] with x hx hv hw
    exact hi x hx.le hv.le hw.le
  exact ⟨r,hr,⟨L,C,le_max_left _ _,rfl,rfl,ht⟩,rfl,rfl⟩

end Hilbert16.Transfer.Layer

