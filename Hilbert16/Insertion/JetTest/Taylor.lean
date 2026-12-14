module

public import Hilbert16.Insertion.DepthRate
public import Hilbert16.Insertion.ContactOrder

@[expose] public section

/-! Taylor coefficients of a lifted field in derivative coordinates.
The expansion parameter is the pivot divided by the width. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.JetTest
open Elimination Box
variable {B D : Box} {A : B.Axis} {F : B.Scalar} {m : ℕ} {C : A.Contacts F m}
variable (R : Axis.Calibrated C D)

def scale (i : ℕ) := R.width (D.atHit i)
def param (i : ℕ) := (R.forward (D.atHit i)).1
def argument (z : D.X × D.Y) := (R.forward z).2 / R.width z
def divided (j : ℕ) (z : D.X × D.Y) := iterate C F j (StateGraph.embed C (R.forward z).1) / R.width z^(m-j)
def table (m : ℕ) (c : ℕ → ℝ) (t : ℝ) := ∑ j ∈ Finset.range (m+1), c j * t^j / j.factorial
def model (z : D.X × D.Y) := table m (fun j => divided R j z) (argument R z)

lemma large : Tendsto (param R) atTop A.rest.ranges :=
  (A.rest.hits.comp R.inc.tendsto_atTop).congr' (R.hit.mono fun _ h => (congrArg Prod.fst h).symm)

lemma unit : ∀ᶠ i in atTop,scale R i≠0 := R.unit.mono fun _ h => h.self_of_nhds

lemma scaled (m : ℕ) (c : ℕ → ℝ) (t r : ℝ) (hr : r≠0) :
    table m c (r*t) / r^m = table m (quotients m c r) t := by
  unfold table quotients
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have he : r^m = r^(m-j) * r^j := by
    rw [← pow_add,Nat.sub_add_cancel (by have := Finset.mem_range.mp hj; omega)]
  rw [he,mul_pow]
  field_simp

lemma expansion {f : ℝ → ℝ} {t : ℝ} (hf : AnalyticOnNhd ℝ f (uIcc 0 t)) (m : ℕ) :
    ∃ a∈uIcc 0 t,f t - table m (jet f 0) t = jet f a (m+1) * t^(m+1) / (m+1).factorial := by
  by_cases he : (0:ℝ)=t
  · subst t
    refine ⟨0,left_mem_uIcc,?_⟩
    rw [table,Finset.sum_eq_single 0]
    · simp [jet]
    · intro i _ hi; simp [hi]
    · simp
  have hu := uniqueDiffOn_uIcc he
  obtain ⟨a,ha,h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=m) he (hf.contDiffOn hu)
  have hh (i : ℕ) : iteratedDerivWithin i f (uIcc 0 t) 0 = jet f 0 i :=
    iteratedDerivWithin_eq_iteratedDeriv hu (hf _ left_mem_uIcc).contDiffAt left_mem_uIcc
  rw [taylor_within_apply] at h
  simp only [hh,smul_eq_mul,sub_zero] at h
  refine ⟨a,uIoo_subset_uIcc_self ha,?_⟩
  unfold jet at *
  rw [← h]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {g : P × ℝ → ℝ}

lemma tower {z : P × ℝ} (h : AnalyticAt ℝ g z) (k : ℕ) :
    vertical g k z = (reverse g).derivative k z := by
  induction k generalizing z with
  | zero => rw [vertical_zero]; rfl
  | succ k ih =>
    have he : vertical g k =ᶠ[𝓝 z] (reverse g).derivative k := h.eventually_analyticAt.mono (fun _ hw => ih hw)
    rw [vertical_succ (analytic_vertical h k).differentiableAt,he.fderiv_eq]
    rfl

theorem change (hp : Core B.ranges (pivot C)) (hf : Core B.ranges F) :
    ∀ᶠ z in A.rest.ranges ×ˢ 𝓝 0,∀ j,vertical (F ∘ realize C) j z = iterate C F j (realize C z) := by
  filter_upwards [C.chart.large,(realize_limit C).eventually hp.analytic,(realize_limit C).eventually hf.analytic]
    with z hz ht hu j
  rw [tower (hu.comp (realize_analytic C hz)) j]
  exact derivative_tower C j hz ht hu

end Hilbert16.Insertion.JetTest

