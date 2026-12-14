module

public import Hilbert16.Interior.LinkActionAnalytic

@[expose] public section

/-! # Exact equality of the original and straightened real transfers -/

noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Action
open Dulac
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {m n : ℕ}

abbrev Point (Q : Type) (n : ℕ) := Additive.Input Q n × ℝ
abbrev Target (Q : Type) (n : ℕ) := Input Q n × ℝ
def target (x : Point Q n) : Target Q n := (pack x.1,x.2)
def Y (x : Point Q n) := params x.1.2.2

structure Path (F : Additive.Input Q n × Plane → ℝ) (H : Input Q n × Plane → ℝ)
    (v : Point Q n → ℝ → ℝ) (r : ℝ) (x : Point Q n) : Prop where
  strict : Strict x.1.2.2
  valid : x ∈ Interior.valid F
  bound : ∀ t ∈ Time, |v x t| ≤ r
  normalized : Solves H (target x) (v x)
  finish : v x 1 = endpoint F x

theorem Path.same {F : Additive.Input Q n × Plane → ℝ} {H : Input Q n × Plane → ℝ}
    {v : Point Q n → ℝ → ℝ} {r : ℝ} {x : Point Q n} (h : Path F H v r x) :
    endpoint H (target x) = endpoint F x := h.normalized.endpoint.trans h.finish

variable (E : Profile n) (up : Bool) {K : Set Q} {f : KernelArg Q n → ℝ} {r : ℝ}

structure GoodG (f : KernelArg Q n → ℝ) (r : ℝ) (x : Point Q n) : Prop where
  path : Path ((Additive.kernel E up).field f) (root E up f) (pathG E up f) r x
  slow : ∀ t ∈ Time, ‖values E up (weights E up) x.1.2.1 (Y x) t‖ ≤ r

theorem goodG [CompleteSpace Q] (G : Envelope f K r r E) {x : Point Q n}
    (h : Strict x.1.2.2) (hk : x.1.1 ∈ K) (ha : ‖x.1.2.1‖ ≤ Additive.cap E G.cap) (hz : |x.2| ≤ G.cap) :
    GoodG E up f r x := by
  obtain ⟨hv,hb,_⟩ := Additive.solve E up G h.toCorner hk ha hz
  have ht t (ht : t ∈ Time) : ‖values E up (weights E up) x.1.2.1 (Y x) t‖ ≤ r := by
    rw [Y,← h.rescaled]
    refine (E.norm_val_le _ h.span_pos.le (h.in_log up ht)).trans (?_ : _ ≤ r)
    exact ((pi_norm_le_iff_of_nonneg G.pos.le).mpr (Additive.rescale_bound E up h.toCorner ha)).trans G.small
  have hs t (ht : t ∈ Time) := (hb _ (h.in_log up ht)).le
  obtain ⟨h₀,h₁⟩ := limitsG E up f h hv
  refine ⟨⟨h,hv,hs,⟨h₀,fun t he => ⟨motionG E up f h hv he,?_⟩⟩,h₁⟩,ht⟩
  have hg a (ha : ‖a‖ ≤ r) := G.analytic (x.1.1,a,pathG E up f x t)
    ⟨hk,mem_closedBall_zero_iff.mpr ha,abs_le.mp (hs _ he)⟩
  exact analytic_root E up h.region he (hg _ (ht _ he)) (hg 0 (by simpa using G.radius.le))

end Hilbert16.Interior.Links.Action

