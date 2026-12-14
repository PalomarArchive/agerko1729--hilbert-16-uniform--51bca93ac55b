module

public import Hilbert16.Interior.LinkStableRead
public import Hilbert16.Interior.LinkChoice
public import Hilbert16.Interior.LinkSignedBox

@[expose] public section

/-! # Bounded parameters and positive affine clocks of the damped model -/

noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Relax
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {n : ℕ} {B : Damped Q n} {p : Q} {d : ℝ} {N : ℕ} {z : ℕ → Fin N → ℝ} {C : Elimination.Flagged z}
    {q : (Fin N → ℝ) →L[ℝ] Point Q n}

def keyMap : Point Q n →L[ℝ] Coord Q n := select (ContinuousLinearMap.snd ℝ _ _)

def Hits (C : Elimination.Flagged z) (q : (Fin N → ℝ) →L[ℝ] Point Q n) (p : Q) (d : ℝ) :=
  ∀ᶠ i in atTop, let x := hits C q i
    dist (keyMap x) (p,0,0) ≤ d ∧ 0 ≤ L x ∧ 0 ≤ W x

theorem model_hits {O : Domain Q} {K : Set Q} {ρ : ℝ} (G : B.Kit O K ρ ρ)
    (hb : B.weighted = false) (hk : K ⊆ closedBall p d) (hr : ρ ≤ d)
    (h : ∀ᶠ i in atTop, hits C q i ∈ (G.domain Domain.whole).U) : Hits C q p d := by
  filter_upwards [h] with i hi
  obtain ⟨hx,ha,hL,hW,_,_,_,hz⟩ := Model.domain_sub O G.subset G.pos ((G.mem_domain _ _).mp hi).1
  refine ⟨small_param.mpr ⟨mem_closedBall.mp (hk hx),ha.trans (G.small.trans hr),hz.trans (G.small.trans hr)⟩,hL,?_⟩
  change 0 ≤ (hits C q i).1.2.2.2
  simpa [Damped.encode,Model.slots,hb] using hW

theorem Hits.key (h : Hits C q p d) : ∃ A : Key C q keyMap (space Q n), dist A.value (p,0,0) ≤ d := by
  have hi : ∀ᶠ i in atTop, ‖keyMap (hits C q i)‖ ≤ d + ‖((p,0,0) : Coord Q n)‖ := by
    filter_upwards [h] with i hi
    exact (norm_le_norm_sub_add _ _).trans (add_le_add_left (by rw [← dist_eq_norm]; exact hi.1) _)
  obtain ⟨A⟩ := Links.key C q keyMap (space Q n) hi
  exact ⟨A,le_of_tendsto ((limit_hits C q A.limit).dist tendsto_const_nhds) (h.mono fun _ h => h.1)⟩

def Low (C : Elimination.Flagged z) (q : (Fin N → ℝ) →L[ℝ] Point Q n) (v : Point Q n →L[ℝ] ℝ) (p : Q) (d : ℝ) :=
  ∃ A : Key C q (select v) (space Q n), dist A.value.1 p ≤ d ∧ ‖A.value.2.1‖ ≤ d ∧ 0 ≤ A.value.2.2

theorem Hits.low (h : Hits C q p d) (v : Point Q n →L[ℝ] ℝ)
    (hv : ∀ᶠ i in atTop, 0 ≤ v (hits C q i)) (hl : Links.low C q v) : Low C q v p d := by
  obtain ⟨M,hM⟩ := hl
  have hh : ∀ᶠ i in atTop, ‖select v (hits C q i)‖ ≤ max (d+‖p‖) (max d M) := by
    filter_upwards [h,hv,hM] with i hi hv hM
    obtain ⟨hp,ha,_⟩ := small_param.mp hi.1
    rw [dist_eq_norm] at hp
    have ht := (norm_le_norm_sub_add _ _).trans (add_le_add_left hp ‖p‖)
    change max _ (max _ |v (hits C q i)|) ≤ _
    rw [abs_of_nonneg hv]
    exact max_le_max ht (max_le_max ha hM)
  obtain ⟨A⟩ := Links.key C q (select v) (space Q n) hh
  have hi := limit_hits C q A.limit
  exact ⟨A,le_of_tendsto (hi.fst_nhds.dist tendsto_const_nhds) (h.mono fun _ h => (small_param.mp h.1).1),
    le_of_tendsto hi.snd_nhds.fst_nhds.norm (h.mono fun _ h => (small_param.mp h.1).2.1),
    ge_of_tendsto hi.snd_nhds.snd_nhds hv⟩

theorem Hits.positive (h : Hits C q p d) {e : ℝ} (he : 0 < e) (v : Point Q n →L[ℝ] ℝ)
    (hv : ∀ᶠ i in atTop, 0 ≤ v (hits C q i)) : ∀ᶠ u in near C (Point Q n), -e ≤ v (arg C q u) := by
  rcases growth C q v hv with hl|hh
  · obtain ⟨A,_,_,ha⟩ := h.low v hv hl
    exact (A.limit.snd_nhds.snd_nhds.eventually_const_lt ((neg_lt_zero.mpr he).trans_le ha)).mono fun _ h => h.le
  exact (high C q v hh.some).eventually_ge_atTop _

theorem Hits.good (h : Hits C q p d) {e r : ℝ} (he : 0 < e) (hd : d < e) (hr : Safe B (closedBall p e) e r) :
    ∀ᶠ u in near C (Point Q n), Good B r (arg C q u) := by
  obtain ⟨A,ha⟩ := h.key
  have ht := (A.limit.dist tendsto_const_nhds).eventually_lt_const (ha.trans_lt hd)
  filter_upwards [ht,h.positive he L (h.mono fun _ h => h.2.1),h.positive he W (h.mono fun _ h => h.2.2)] with u hu hL hW
  obtain ⟨hp,ha,hz⟩ := small_param.mp hu.le
  exact hr _ ⟨mem_closedBall.mpr hp,ha,hL,hW,hz⟩

end Hilbert16.Interior.Links.Relax

