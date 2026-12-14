module

public import Hilbert16.Transfer.Sector.Growth

@[expose] public section

/-! Coefficients with controlled inverse-power jets.
The large-variable comparison starts at a radius linear in
the degree of the positive powers. -/

noncomputable section
namespace Hilbert16.Transfer.Sector
open Set Filter Topology Metric
variable {f g : ℂ → ℂ} {z w v : ℂ} {Ω : Set ℂ} {M a b t x : ℝ}

namespace Plane

def raise (P : Plane) (r : ℝ) : Plane := {P with size := max P.size r, large := P.large.trans (le_max_left _ _)}

@[simp] lemma raised (P : Plane) (r : ℝ) :
    z ∈ (P.raise r).region ↔ z ∈ P.region ∧ r < P.R z := by
  simp only [region,mem_ofPred_eq,R,raise,max_lt_iff]
  tauto

end Plane

structure Kernel where
  funOf : ℂ → ℂ
  coeff : ℕ → ℂ

def Kernel.term (F : Kernel) (s : ℝ) (i : ℕ) (z : ℂ) := F.coeff i * power (s-i) z
def Kernel.poly (F : Kernel) (s : ℝ) (j : ℕ) (z : ℂ) := ∑ i ∈ Finset.range j, F.term s i z
def Kernel.error (F : Kernel) (s : ℝ) (j : ℕ) := F.funOf - F.poly s j

@[simp] lemma Kernel.poly_zero (F : Kernel) (s : ℝ) (z : ℂ) : F.poly s 0 z = 0 := by simp [poly]
lemma Kernel.poly_succ (F : Kernel) (s : ℝ) (j : ℕ) (z : ℂ) :
    F.poly s (j+1) z = F.poly s j z + F.term s j z := Finset.sum_range_succ _ _

@[simp] lemma Kernel.error_zero (F : Kernel) (s : ℝ) (z : ℂ) : F.error s 0 z = F.funOf z := by simp [error]
lemma Kernel.error_succ (F : Kernel) (s : ℝ) (j : ℕ) (z : ℂ) :
    F.error s (j+1) z = F.error s j z - F.term s j z := by rw [error,Pi.sub_apply,poly_succ,sub_add_eq_sub_sub]; rfl

variable {P : Plane} {D : Profile} {F : Kernel} {k C r s u : ℝ}

lemma Kernel.poly_hol (F : Kernel) (s : ℝ) (j : ℕ) : AnalyticOnNhd ℂ (F.poly s j) P.region :=
  fun _ hz => Finset.analyticAt_fun_sum _ fun _ _ => analyticAt_const.mul (power_hol _ hz)

namespace Profile
variable (D)

def far (P : Plane) (k : ℝ) := P.raise (k*(D.high+1))
def budget (C : ℝ) (i : ℕ) := (C*(D.size+i))^i
def cost (k C : ℝ) (i : ℕ) (x : ℝ) := D.weight k x * D.budget C i * (2/x)^i

@[simp] lemma budget_zero (C : ℝ) : D.budget C 0=1 := by simp [budget]
@[simp] lemma cost_zero (k C x : ℝ) : D.cost k C 0 x = D.weight k x := by simp [cost]
lemma budget_nonneg (hC : 0 ≤ C) (i : ℕ) : 0 ≤ D.budget C i :=
  pow_nonneg (mul_nonneg hC (add_nonneg D.size_pos (Nat.cast_nonneg _))) _
lemma cost_nonneg (hC : 0 ≤ C) (hx : 0 ≤ x) (k : ℝ) (i : ℕ) : 0 ≤ D.cost k C i x :=
  mul_nonneg (mul_nonneg (D.weight_pos _ _).le (D.budget_nonneg hC _)) (by positivity)
lemma near (hz : z ∈ (D.far P k).region) : z ∈ P.region := (P.raised _).mp hz |>.1

variable {D}
lemma Steep.far (h : D.Steep P k a) : D.Steep (D.far P k) k a :=
  ⟨h.margin,h.fast.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))⟩

lemma Steep.slowCost (h : D.Steep P k a) (hf : AnalyticOnNhd ℂ f P.region) (hM : 0 ≤ M)
    (hC : 0 ≤ C) {i : ℕ} (hb : ∀ z ∈ P.region, ‖f z‖ ≤ M*D.cost k C i (P.R z)) :
    P.Slow a f (fun z => M*D.cost k C i (P.R z)) := by
  refine ⟨h.nz,hf,?_,fun z hz t ht => (hb _ (P.move hz a ht)).trans ?_⟩
  · intro z hz
    have hr := zero_lt_one.trans_le (P.big hz)
    have hi := (D.weight_cont k hr).comp P.continuousR.continuousAt
    exact (continuousAt_const.mul ((hi.mul continuousAt_const).mul
      ((continuousAt_const.div P.continuousR.continuousAt hr.ne').pow _))).continuousWithinAt
  have hv := h.ray hz ht
  have hp := zero_lt_one.trans_le (P.big hz)
  have hr := hp.trans_le hv.1
  have hu := D.budget_nonneg hC i
  have hh := D.weight_pos k (P.R z)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hM
  simp only [cost,mul_right_comm _ _ (Real.exp _)]
  gcongr
  · exact hv.2
  exact hv.1

end Profile

structure Valid (P : Plane) (D : Profile) (k C : ℝ) (F : Kernel) (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  size : 1 ≤ C
  shift : 1 ≤ k
  hol : AnalyticOnNhd ℂ F.funOf P.region
  bound : ∀ z ∈ P.region, ‖F.funOf z‖ ≤ M * D.weight k (P.R z)
  coeff : ∀ i, ‖F.coeff i‖ ≤ M * D.budget C i
  error : ∀ j z, z ∈ (D.far P k).region → ‖F.error D.exp j z‖ ≤ M * D.cost k C j (P.R z)

namespace Valid
variable (h : Valid P D k C F M)
include h

lemma pos : 0 ≤ C := zero_le_one.trans h.size

lemma term (hz : z ∈ P.region) (i : ℕ) : ‖F.term D.exp i z‖ ≤ M * D.cost k C i (P.R z) := by
  rw [Kernel.term,norm_mul]
  exact (mul_le_mul (h.coeff i) (D.term_le k hz i) (norm_nonneg _) (mul_nonneg h.nonneg (D.budget_nonneg h.pos _))).trans_eq
    (by unfold Profile.cost; ring)

lemma enlarge (hM : M ≤ a) : Valid P D k C F a := by
  refine ⟨h.nonneg.trans hM,h.size,h.shift,h.hol,fun z hz => (h.bound _ hz).trans ?_,
    fun i => (h.coeff i).trans ?_,fun j z hz => (h.error _ _ hz).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right hM (D.weight_pos _ _).le
  · exact mul_le_mul_of_nonneg_right hM (D.budget_nonneg h.pos _)
  exact mul_le_mul_of_nonneg_right hM (D.cost_nonneg h.pos (zero_le_one.trans (P.big (D.near hz))) _ _)

end Valid
end Hilbert16.Transfer.Sector

