module

public import Hilbert16.Interior.LinkActionCases
public import Hilbert16.Interior.LinkWideBox

@[expose] public section

/-! # A sufficient criterion for independent additive tests -/

noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Action
open Dulac Elimination
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {n : ℕ} {p : Q} {b e d r : ℝ} {F : Additive.Input Q n × Plane → ℝ}
    {H : Input Q n × Plane → ℝ} {G : ℝ → Point Q n → Prop}

theorem ready (hb : 0 < b) (he : e < d) (hd : d ≤ r) (hr : r < 1/2) (D : Domain (Point Q n))
    (hf : AnalyticOnNhd ℝ (endpoint F) (closure D.U))
    (hi : ∀ x ∈ D.U, dist (nearArgs x) (p,0,0) ≤ e ∧ b ≤ lower x ∧ 0 < L x)
    (hh : ∀ x, Narrow p b d x → G r x)
    (hs : ∀ x, G r x → endpoint H (target x) = endpoint F x)
    (hy : ∀ y, dist y (p,0,0) ≤ e → ∀ W ≥ (0:ℝ), flat y W ∈ valid H)
    (hk : ∀ {N : ℕ} {z : ℕ → Fin N → ℝ} (C : Flagged z) (q : (Fin N → ℝ) →L[ℝ] Point Q n),
      Hits C q p b e → (∀ᶠ w in near C (Point Q n), G r (arg C q w)) →
      ∀ _T : Bridge.Clock C (L ∘ q ∘ C.back), Relative C q Y r → Displaced C q (endpoint F))
    (ha : ∀ {N : ℕ} {z : ℕ → Fin N → ℝ} (C : Flagged z) (q : (Fin N → ℝ) →L[ℝ] Point Q n),
      Hits C q p b e → (∀ᶠ w in near C (Point Q n), G r (arg C q w)) →
      ∀ T : Bridge.Clock C (L ∘ q ∘ C.back), Ahead T →
      ∀ l, Bridge.Reads C (Bridge.directions (endpoint F) l ∘ q ∘ C.back) Bridge.sourceRings) :
    Bridge.Code {a | a.Channels Bridge.sourceRings} D.U (endpoint F) := by
  have ht x (hx : x ∈ D.U) := hi x hx
  have hv : EqOn (endpoint H ∘ target) (endpoint F) D.U := fun x hx =>
    hs _ (hh _ ⟨(ht x hx).1.trans he.le,(half_lt_self hb).le.trans (ht x hx).2.1,(ht x hx).2.2⟩)
  refine WithLogs.code (a := atom F D hf) (v := L) (w := lower) ?_
    (fun x hx => ⟨(ht x hx).2.2,hb.trans_le (ht x hx).2.1⟩)
  intro N z C q hx hw hL hq l
  have hm : Hits C q p b e := hx.mono fun _ hx => ⟨(ht _ hx).1,(ht _ hx).2.1,(ht _ hx).2.2.le⟩
  have hu (T : Bridge.Clock C (L ∘ q ∘ C.back)) := (hm.narrow hb he T).mono fun _ h => hh _ h
  exact hm.divide hb (he.trans_le hd) hr hL hq hw D hf hx hv hy (fun T => hk C q hm (hu T) T)
    (fun T => ha C q hm (hu T) T) l

theorem cap_le (a : Amplitudes n) {c : ℝ} (hc : 0 ≤ c) : c/Real.exp ‖a‖ ≤ c :=
  div_le_self hc (Real.one_le_exp (norm_nonneg _))

theorem root_envelope (E : Profile n) {f : KernelArg Q n → ℝ} (h : AnalyticAt ℝ f (p,0,0)) (he : 0 < e) :
    ∃ d > (0:ℝ), d < e ∧ Nonempty (Envelope f (closedBall p d) d d E) := by
  obtain ⟨r,hr,hf⟩ := Metric.eventually_nhds_iff.mp h.eventually_analyticAt
  let d := min (r/2) (e/2)
  have hd : 0 < d := lt_min (half_pos hr) (half_pos he)
  have hh : d < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  refine ⟨d,hd,(min_le_right _ _).trans_lt (half_lt_self he),Envelope.construct E (isCompact_closedBall ..) hd hd ?_⟩
  rintro x ⟨hx,ha,hz⟩
  apply hf
  simp only [Prod.dist_eq,max_lt_iff,dist_zero_right,Real.norm_eq_abs]
  exact ⟨(mem_closedBall.mp hx).trans_lt hh,(mem_closedBall_zero_iff.mp ha).trans_lt hh,(abs_le.mpr hz).trans_lt hh⟩

end Hilbert16.Interior.Links.Action
