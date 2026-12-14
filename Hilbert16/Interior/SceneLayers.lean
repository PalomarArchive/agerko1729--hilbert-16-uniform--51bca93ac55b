module

public import Hilbert16.Interior.SceneProfiles

@[expose] public section

/-! # A uniform independent transfer box at a limiting profile -/

noncomputable section
open Set Filter Metric
open scoped Topology
namespace Hilbert16.Interior.Scene
open Diagonal

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] {n : ℕ}

theorem near_box {p : Q} {ok : KernelArg Q n → Prop} (h : ∀ᶠ w in 𝓝 (p,0,0), ok w) :
    ∃ (O : Domain Q) (K : Set Q) (ρ : ℝ), p ∈ O.U ∧ O.U ⊆ K ∧ IsCompact K ∧ 0 < ρ ∧
      ∀ w ∈ K ×ˢ closedBall 0 ρ ×ˢ Icc (-ρ) ρ, ok w := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨O,ho,hs⟩ := inner_domain (closedBall_mem_nhds p (half_pos hr))
  refine ⟨O,closedBall p (r/2),r/2,ho,hs,isCompact_closedBall ..,half_pos hr,fun w hw => h ?_⟩
  rw [mem_ball,Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff,dist_zero_right w.2.2,Real.norm_eq_abs]
  exact ⟨(mem_closedBall.mp hw.1).trans_lt (half_lt_self hr),
    (mem_closedBall.mp hw.2.1).trans_lt (half_lt_self hr),(abs_le.mpr hw.2.2).trans_lt (half_lt_self hr)⟩

theorem local_box (B : Box Q n) {p : Q} (h : AnalyticAt ℝ B.f (p,0,0)) :
    ∃ (O : Domain Q) (K : Set Q) (ρ : ℝ), 0 < ρ ∧ p ∈ O.U ∧ Nonempty (B.Kit O K ρ ρ) := by
  obtain ⟨O,K,ρ,ho,hs,hk,hρ,ha⟩ := near_box h.eventually_analyticAt
  exact ⟨O,K,ρ,hρ,ho,B.kit O hk hs hρ hρ ha⟩

theorem local_root (B : Damped Q n) {p : Q} (h : AnalyticAt ℝ B.f (p,0,0))
    (hu : AnalyticAt ℝ B.unit (p,0)) (hp : 0 < B.unit (p,0)) :
    ∃ (O : Domain Q) (K : Set Q) (ρ : ℝ), 0 < ρ ∧ p ∈ O.U ∧ Nonempty (B.Kit O K ρ ρ) := by
  have ht : ContinuousAt (fun w : KernelArg Q n => (w.1,w.2.1)) (p,0,0) := by fun_prop
  obtain ⟨O,K,ρ,ho,hs,hk,hρ,ha⟩ := near_box (h.eventually_analyticAt.and
    (ht.tendsto.eventually (hu.eventually_analyticAt.and (hu.continuousAt (Ioi_mem_nhds hp)))))
  have hi (v) (hv : v ∈ K ×ˢ closedBall (0:Amplitudes n) ρ) :=
    (ha (v.1,v.2,0) ⟨hv.1,hv.2,neg_nonpos.mpr hρ.le,hρ.le⟩).2
  exact ⟨O,K,ρ,hρ,ho,B.kit O hk hs hρ hρ
    ⟨fun w hw => (ha w hw).1,fun v hv => (hi v hv).1,fun v hv => (hi v hv).2.le⟩⟩

def direction (u : ℚ) := decide (u < 0)

theorem direction_rate (u : ℚ) : rate (direction u) |(u:ℝ)| = u := by
  by_cases h : u < 0
  · simp [direction,rate,h,abs_of_neg (show (u:ℝ) < 0 by exact_mod_cast h)]
  simp [direction,rate,h,abs_of_nonneg (show (0:ℝ) ≤ u by exact_mod_cast le_of_not_gt h)]

def profile (r : Fin n → ℚ) (hr : ∀ i, r i ≠ 0) : Profile n :=
  ⟨fun i => direction (r i),fun i => |(r i:ℝ)|,fun i => abs_pos.mpr (by exact_mod_cast hr i)⟩

def box (r : Fin n → ℚ) (hr : ∀ i, r i ≠ 0) (l : ℚ) (f : KernelArg Q n → ℝ) : Box Q n where
  layers := profile r hr
  weighted := decide (l ≠ 0)
  start := direction l
  lam := if l = 0 then 1 else |(l:ℝ)|
  pos := by split; exact zero_lt_one; rename_i h; exact abs_pos.mpr (by exact_mod_cast h)
  f := f

omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] in
theorem box_r (r : Fin n → ℚ) (hr) (l : ℚ) (f : KernelArg Q n → ℝ) :
    (box r hr l f).r = |(l:ℝ)| := by by_cases h : l = 0 <;> simp [box,Box.r,h]

omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] in
theorem box_X (r : Fin n → ℚ) (hr) (l : ℚ) (f : KernelArg Q n → ℝ) (v : Space Q n) (b t : ℝ) :
    (box r hr l f).X (v.1,v.2,b) t = (monomials r v t).2 := by
  funext i
  simp only [box,Box.X,profile,wave,direction_rate,monomials]

omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] in
theorem box_gain (r : Fin n → ℚ) (hr) (l : ℚ) (f : KernelArg Q n → ℝ) (v : Space Q n) (b t : ℝ) :
    (box r hr l f).gain (v.1,v.2,b) t = b*Real.exp ((l:ℝ)*t) := by
  rw [Box.gain,box_r]
  simp only [box,wave,direction_rate]

theorem profile_grid (r : Fin n → ℚ) (hr) : Bridge.listed (profile r hr) :=
  fun i => ⟨|r i|,by simp [profile]⟩

omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] in
theorem box_grid (r : Fin n → ℚ) (hr) (l : ℚ) (f : KernelArg Q n → ℝ) :
    Bridge.ordinary (box r hr l f) := by
  refine ⟨profile_grid r hr,?_⟩
  by_cases h : l = 0
  · exact ⟨1,by simp [box,h]⟩
  exact ⟨|l|,by simp [box,h]⟩

end Hilbert16.Interior.Scene
