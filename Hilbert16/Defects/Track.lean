module

public import Hilbert16.Defects.Uniform
public import Hilbert16.Defects.Vertical

@[expose] public section

/-! The comparison estimates in increasing order of scale. The current
logarithm is indexed by the predecessor of i. -/

noncomputable section

namespace Hilbert16.Defects

open Set Filter Topology Flags Flags.Layout

variable {S : Set ℝ} {M K : ℝ} {n : ℕ} {i j : Fin (n+1)}

def rateOf (f : ℝ → ℝ) (h : ∀ u ∈ S, PointRate f u) : Rate S where
  val := f
  speed := deriv f
  acc := deriv (deriv f)
  first u hu := (h u hu).first
  second u hu := (h u hu).second
  large u hu := (h u hu).large
  lower u hu := (h u hu).lower
  upper u hu := (h u hu).upper
  acceleration u hu := (h u hu).acceleration

/-- The ray estimates on one real interval. -/
structure Track (S : Set ℝ) (M : ℝ) (F : Fin (n+1) → ℝ → ℝ) (i : Fin (n+1)) : Prop where
  convex : Convex ℝ S
  nz : i ≠ 0
  fixed : 2 ≤ M
  value : ∀ j u, u ∈ S → PointRate (F j) u
  gap : ∀ j k, k < j → ∀ u ∈ S, PointRate (F j - F k) u
  adjacent : ∀ u ∈ S, deriv (F i) u - deriv (F (prev i)) u ≤
    M * (F i u - F (prev i) u) * deriv (F (prev i)) u

namespace Track

variable {F : Fin (n+1) → ℝ → ℝ} (E : Track S M F i) {k : Fin (n+1)} {u : ℝ}

def log (j : Fin (n+1)) := rateOf (F j) (E.value j)

def between (h : k < j) := rateOf (F j - F k) (E.gap j k h)

def g := E.between (prev_lt E.nz)

lemma diff_speed (h : k < j) (hu : u ∈ S) :
    (E.between h).speed u = deriv (F j) u - deriv (F k) u :=
  ((E.value _ _ hu).first.sub (E.value _ _ hu).first).deriv

lemma speed (hu : u ∈ S) : E.g.speed u = deriv (F i) u - deriv (F (prev i)) u :=
  E.diff_speed _ hu

lemma adj (u : ℝ) (hu : u ∈ S) : E.g.speed u ≤ M * E.g.val u * (E.log (prev i)).speed u := by
  rw [E.speed hu]
  exact E.adjacent u hu

include E

lemma le (h : k ≤ j) (hu : u ∈ S) : F k u ≤ F j u := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  exact sub_nonneg.mp ((E.between h).pos hu).le

lemma sub_rate (h : k ≤ j) (hu : u ∈ S) :
    0 ≤ deriv (F j) u - deriv (F k) u ∧ deriv (F j) u - deriv (F k) u ≤ (F j u - F k u)^2 := by
  rcases h.eq_or_lt with rfl | h
  · simp
  rw [← E.diff_speed h hu]
  exact ⟨((E.between h).speed_pos hu).le, (E.between h).upper_sq hu⟩

end Track

variable {F : Fin (n+1) → ℝ → ℝ} {E : Track S M F i}

/-- Quantitative phase estimates shared by both defect forms on band j.
z contains the complex logarithms at u + it. -/
structure Site (E : Track S M F i) (j : Fin (n+1)) (K : ℝ) where
  current : prev i ≤ j
  const : M ≤ K
  u : ℝ
  hu : u ∈ S
  t : ℝ
  width : |t| * F (prev i) u ≤ K
  z : Fin (n+1) → ℂ
  phases : ∀ k ≤ j, ∀ l < k, PhaseComparison (z k).im (z l).im (deriv (F k) u) (deriv (F l) u)
  sector : |(z j).im| ≤ Real.pi / 2
  angle : 0 < Real.cos (z (prev i)).im
  x : ℝ
  nonneg : 0 ≤ x
  upper : x ≤ M * Real.exp (F (prev i) u) * Real.cos (z (prev i)).im

namespace Site

variable (Q : Site E j K) {k l : Fin (n+1)}

def D (k : Fin (n+1)) := deriv (F k) Q.u
def η (k : Fin (n+1)) := Real.cos (Q.z k).im
def X (k : Fin (n+1)) := F k Q.u

lemma D_pos (k) : 0 < Q.D k := (E.log k).speed_pos Q.hu
lemma X_pos (k) : 0 < Q.X k := (E.log k).pos Q.hu
lemma X_one (k) : 1 ≤ Q.X k := le_trans (by norm_num) ((E.log k).large Q.u Q.hu)
lemma D_le (h : k ≤ l) : Q.D k ≤ Q.D l := sub_nonneg.mp (E.sub_rate h Q.hu).1
lemma X_le (h : k ≤ l) : Q.X k ≤ Q.X l := E.le h Q.hu
lemma D_upper (k) : Q.D k ≤ Q.X k ^ 2 := (E.log k).upper_sq Q.hu
lemma η_le (k) : Q.η k ≤ 1 := Real.cos_le_one _

lemma in_sector (hk : k ≤ j) : |(Q.z k).im| ≤ Real.pi/2 := by
  rcases hk.eq_or_lt with rfl | h
  · exact Q.sector
  exact (Q.phases j le_rfl _ h).le.trans Q.sector

lemma η_nonneg (hk : k ≤ j) : 0 ≤ Q.η k :=
  Real.cos_nonneg_of_mem_Icc (abs_le.mp (Q.in_sector hk))

lemma η_mono (hl : l ≤ k) (hk : k ≤ j) : Q.η k ≤ Q.η l := by
  rcases hl.eq_or_lt with rfl | h
  · exact le_rfl
  rw [η,η,← Real.cos_abs (Q.z k).im,← Real.cos_abs (Q.z l).im]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
    ((Q.in_sector hk).trans (half_le_self Real.pi_pos.le)) (Q.phases k hk _ h).le

def point : Point S K where
  convex := E.convex
  τ := E.log (prev i)
  g := E.g
  adj u hu := (E.adj u hu).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right Q.const (E.g.pos hu).le) ((E.log (prev i)).speed_pos hu).le)
  const := E.fixed.trans Q.const
  u := Q.u
  hu := Q.hu
  t := Q.t
  η := Q.η (prev i)
  cos_pos := Q.angle
  cos_le := Q.η_le _
  x := Q.x
  nonneg := Q.nonneg
  upper := Q.upper.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right Q.const (Real.exp_pos _).le) Q.angle.le)
  width := Q.width

lemma top : Q.point.T = Q.X i := by
  change F (prev i) Q.u + (F i Q.u - F (prev i) Q.u) = F i Q.u
  ring

lemma speed : Q.point.g.speed Q.point.u = Q.D i - Q.D (prev i) := E.speed Q.hu

lemma tube : Q.point.V = Real.exp (Q.X i) / Q.D i := by
  rw [Point.V, Q.top,Q.speed]
  change _ / (Q.D (prev i) + (Q.D i - Q.D (prev i))) = _
  ring

end Site
end Hilbert16.Defects

