module

public import Hilbert16.Insertion.Thick
public import Hilbert16.Elimination.Ordinary

@[expose] public section

/-! Sets of the drift filter contain uniform open balls around
all sufficiently late hits. -/

noncomputable section
open Filter Set Function Metric Topology
namespace Hilbert16.Elimination.Box
open Reexpansion
variable (B : Box)

theorem thick_iff {p : B.X × B.Y → Prop} : (∀ᶠ z in B.thick.ranges, p z) ↔
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ i in atTop, ∀ z ∈ ball (B.atHit i) r, p z := by
  change (∀ᶠ z in B.drift ×ˢ 𝓝 B.b, p z) ↔ _
  rw [B.thick_at,eventually_map]
  constructor
  · intro h
    obtain ⟨A,hA,U,hU,hh⟩ := mem_prod_iff.mp h
    obtain ⟨I,hI,V,hV,hv⟩ := mem_prod_iff.mp hA
    obtain ⟨s,hs,hS⟩ := Metric.mem_nhds_iff.mp hV
    obtain ⟨t,ht,hT⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨min s (t/2),lt_min hs (half_pos ht),?_⟩
    filter_upwards [hI, B.hy.eventually (ball_mem_nhds _ (half_pos ht))] with i hi hy z hz
    rw [mem_ball,Prod.dist_eq,max_lt_iff] at hz
    have hx : z.1 - B.x i ∈ V := by
      apply hS
      rw [mem_ball,dist_zero_right,← dist_eq_norm]
      exact hz.1.trans_le (min_le_left _ _)
    have hu : z.2 ∈ U := hT (by
      refine (dist_triangle _ (B.y i) _).trans_lt ?_
      rw [← add_halves t]
      exact add_lt_add (hz.2.trans_le (min_le_right _ _)) hy)
    have he := hh (a := ((i,z.1-B.x i),z.2)) ⟨hv ⟨hi,hx⟩,hu⟩
    change p (B.x i + (z.1 - B.x i),z.2) at he
    rwa [add_sub_cancel] at he
  rintro ⟨r,hr,h⟩
  filter_upwards [(tendsto_fst.comp tendsto_fst).eventually
      (h.and (B.hy.eventually (ball_mem_nhds _ (half_pos hr)))),
    (tendsto_snd.comp tendsto_fst).eventually (ball_mem_nhds (0:B.X) hr),
    tendsto_snd.eventually (ball_mem_nhds B.b (half_pos hr))] with z hz hx hy
  apply hz.1
  change dist (B.x z.1.1 + z.1.2,z.2) (B.x z.1.1,B.y z.1.1) < r
  rw [Prod.dist_eq,max_lt_iff]
  refine ⟨?_,(dist_triangle _ B.b _).trans_lt ?_⟩
  · simpa only [mem_ball,comp_apply,dist_eq_norm,sub_zero,add_sub_cancel_left] using hx
  rw [← add_halves r,dist_comm B.b]
  exact add_lt_add hy hz.2

theorem thick_open : B.thick.nearby = B.thick.ranges := by
  apply le_antisymm _ B.thick.ranges_le_nearby
  intro U hU
  obtain ⟨r,hr,h⟩ := B.thick_iff.mp hU
  apply eventually_bind.mpr
  exact B.thick_iff.mpr ⟨r,hr,h.mono fun _ hi _ hz => (isOpen_ball.eventually_mem hz).mono hi⟩

theorem late_balls {ι : Type*} {l : Filter ι} {σ : ι → ℕ} (hσ : Tendsto σ l atTop)
    {r : ι → ℝ} (hr : Tendsto r l (𝓝 0)) :
    Tendsto Prod.snd (over l (fun i => closedBall (B.atHit (σ i)) (r i))) B.thick.ranges := by
  intro U hU
  obtain ⟨s,hs,h⟩ := B.thick_iff.mp hU
  apply over_iff.mpr
  filter_upwards [hσ.eventually h,hr.eventually (Iio_mem_nhds hs)] with i hi he z hz
  exact hi _ (closedBall_subset_ball he hz)

theorem power_tube {ι : Type*} {l : Filter ι} {σ : ι → ℕ} (hσ : Tendsto σ l atTop)
    (L : Floor l) {a : ℕ} (ha : a ≠ 0) :
    Tendsto Prod.snd (over l (balls L (B.atHit ∘ σ) a)) B.thick.ranges :=
  B.late_balls hσ (by simpa only [zero_pow ha] using L.zero.pow a)

end Hilbert16.Elimination.Box
