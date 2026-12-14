module

public import Hilbert16.Interior.LinkTwinHits

@[expose] public section

/-! # Divergence of both annulus clocks -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Interior.Links.Twin
open Dulac TwoClock
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {m n : ℕ} {D : Cone m n} (U : Units D) {p : Q} {f : Arg Q m n → ℝ} {r d : ℝ}

theorem actual {x : Point Q m n} (hl : L x ≠ 0) {e : ℝ} (hr : r ≤ e) (h : Good D f r x) :
    AnalyticAt ℝ (endpoint (D.kernel.field f)) x ∧
      Dual.Actual e (profile U) (f ∘ separate) (join x) (scaled U x/L x) (L x)
        (endpoint (D.kernel.field f) x) := by
  refine ⟨analytic_endpoint h.valid,solution (D.kernel.field f) x,(solves h.valid).1,rfl,fun t ht => ?_⟩
  rw [← coupled U f hl]
  exact ⟨(h.state t ht).trans hr,((solves h.valid).2 _ ht).1⟩

variable {N : ℕ} {z : ℕ → Fin N → ℝ} {C : Elimination.Flagged z}
    {q : (Fin N → ℝ) →L[ℝ] Point Q m n}
    (T : Bridge.Clock C (L ∘ q ∘ C.back)) (S : Bridge.Clock C (scaled U ∘ q ∘ C.back))

theorem Hits.dominates (h : Hits C q D p d) : S.r ≤ T.r := by
  by_contra! ha
  have hh := relative_near q (scaled U) L S (relative_lt S T ha)
  have hi := (limit_hits C q (k := fun x => L x/scaled U x) hh).const_mul (U.s*D.high)
  have hp : 1 ≤ U.s*D.high*0 := by
    apply ge_of_tendsto hi
    filter_upwards [h.lt] with i hi
    let x := hits C q i
    change 1 ≤ U.s*D.high*(L x/(U.s*W x))
    rw [← mul_div_assoc,le_div_iff₀ (mul_pos U.pos hi.2.1),one_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left hi.2.2.le U.pos.le
  norm_num at hp

include T S in
theorem Hits.high (h : Hits C q D p d) (G : Room U f p r) (hd : d < gap U G) (H : Joint U f p)
    (hr : r ≤ H.ε) (hs : Proxy C (L ∘ q) (scaled U ∘ q)) :
    Displaced C q (endpoint (D.kernel.field f)) := by
  obtain ⟨K,hk⟩ := h.key
  have he := (hk.trans_lt hd).trans_le ((min_le_left _ _).trans (G.small.trans hr))
  have hL := (Links.high C q L T).eventually_gt_atTop 0
  rcases (h.dominates U T S).eq_or_lt with ha|ha
  · obtain ⟨hu,hv⟩ := h.good U G hd T (relative_near q L (scaled U) T (relative_eq T S ha))
    refine H.paired K T S ha (principal U (slope_pos T S) hu) he ?_
    filter_upwards [hv,hL] with x hv hL
    exact actual U hL.ne' hr hv
  obtain ⟨hu,hv⟩ := h.good U G hd T (relative_near q L (scaled U) T (relative_lt T S ha))
  refine H.ordered K T S ha (Proxy.split T S hs ha) (origin U hu) he ?_
  filter_upwards [hv,hL] with x hv hL
  exact actual U hL.ne' hr hv

end Hilbert16.Interior.Links.Twin
