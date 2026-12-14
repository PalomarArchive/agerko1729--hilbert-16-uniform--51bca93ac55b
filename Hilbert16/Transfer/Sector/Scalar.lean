module

public import Hilbert16.Transfer.Sector.Primitive
public import Hilbert16.Transfer.Sector.Product

@[expose] public section

/-! Operations on a single exponent. Division by the
independent variable shifts the jet and leaves the exponent
label unchanged. -/

noncomputable section
namespace Hilbert16.Transfer.Sector
open Set Filter Topology Metric
variable {f g : ℂ → ℂ} {z w v : ℂ} {Ω : Set ℂ} {M a b t x : ℝ}
variable {P : Plane} {D : Profile} {F G : Kernel} {k C r s u : ℝ}

namespace Kernel

def mon (s : ℝ) : Kernel := ⟨power s,fun i => if i=0 then 1 else 0⟩
def scale (F : Kernel) (a : ℂ) : Kernel := ⟨fun z => a*F.funOf z,fun i => a*F.coeff i⟩
def shift (F : Kernel) : Kernel :=
  ⟨fun z => F.funOf z/z,fun i => if i=0 then 0 else F.coeff (i-1)⟩
def residue (F : Kernel) (s : ℝ) : Kernel := ⟨fun _ => F.res s,F.take s⟩

lemma mon_exact (j : ℕ) : (mon s).error s (j+1) z = 0 := by
  induction j with
  | zero => simp [error,term,poly,mon]
  | succ j ih => rw [error_succ,ih]; simp [term,mon]

lemma scale_error (F : Kernel) (u : ℂ) (j : ℕ) :
    (F.scale u).error s j z = u*F.error s j z := by
  simp only [error,Pi.sub_apply,poly,term,scale,mul_sub,mul_assoc,Finset.mul_sum]

lemma shift_term (F : Kernel) (s : ℝ) (hz : z ≠ 0) (i : ℕ) :
    F.shift.term s (i+1) z = F.term s i z/z := by
  simp only [term,shift,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,Nat.cast_succ]
  rw [← sub_sub,power_sub,power_one hz,mul_div_assoc]

lemma shift_error (F : Kernel) (s : ℝ) (hz : z ≠ 0) (j : ℕ) :
    F.shift.error s (j+1) z = F.error s j z/z := by
  induction j with
  | zero => simp [error,poly,term,shift]
  | succ j ih => rw [error_succ,ih,shift_term _ _ hz,error_succ,sub_div]

variable {j : ℕ}

lemma res_after (F : Kernel) (s : ℝ) (hj : stop s ≤ j) :
    (F.residue s).error s j z=0 := by
  have he (i : ℕ) : (F.residue s).term s i z=F.take s i := by
    unfold term residue take
    split_ifs with h <;> simp [h]
  change F.res s - (F.residue s).poly s j z = _
  rw [sub_eq_zero,poly]
  simp_rw [he]
  exact Finset.sum_subset (Finset.range_mono hj) fun i _ hi =>
    F.take_of_lt ((after _ _).mp (le_of_not_gt (mt Finset.mem_range.mpr hi)))

lemma res_before (F : Kernel) (s : ℝ) (hj : j < stop s) :
    (F.residue s).error s j z=F.res s := by
  change F.res s - (F.residue s).poly s j z=_
  rw [sub_eq_self]
  refine Finset.sum_eq_zero fun i hi => ?_
  have ht := (Nat.cast_lt.mpr (Finset.mem_range.mp hi)).trans_le ((lt_stop _ _).mp hj)
  simp [term,residue,take,ht.ne']

end Kernel

namespace Valid

lemma mon (P : Plane) (D : Profile) (hC : 1 ≤ C) (hk : 1 ≤ k) :
    Valid P D k C (Kernel.mon D.exp) 1 := by
  refine ⟨zero_le_one,hC,hk,fun _ hz => power_hol _ hz,fun _ hz => by simpa [Kernel.mon] using D.power_le k hz,?_,?_⟩
  · intro i
    by_cases hi : i=0
    · simp [Kernel.mon,hi]
    simpa [Kernel.mon,hi] using D.budget_nonneg (zero_le_one.trans hC) i
  intro j z hz
  cases j with
  | zero => simpa [Kernel.mon] using D.power_le k (D.near hz)
  | succ j =>
    rw [Kernel.mon_exact,norm_zero,one_mul]
    exact D.cost_nonneg (zero_le_one.trans hC) (zero_le_one.trans (P.big (D.near hz))) _ _

variable (h : Valid P D k C F M)
include h

lemma scale (u : ℂ) : Valid P D k C (F.scale u) (‖u‖*M) := by
  refine ⟨mul_nonneg (norm_nonneg _) h.nonneg,h.size,h.shift,fun _ hz => analyticAt_const.mul (h.hol _ hz),?_,?_,?_⟩
  · intro z hz; simp only [Kernel.scale,norm_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.bound _ hz) (norm_nonneg _)
  · intro j; simp only [Kernel.scale,norm_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.coeff _) (norm_nonneg _)
  intro j z hz; rw [Kernel.scale_error,norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.error _ _ hz) (norm_nonneg _)

lemma grows (j : ℕ) : D.budget C j ≤ D.budget C (j+1) := by
  have hd := D.size_pos
  have hc := h.size
  have ht : (1:ℝ) ≤ C*(D.size+↑(j+1)) := one_le_mul_of_one_le_of_one_le hc (by
    rw [Nat.cast_succ]; linarith [Nat.cast_nonneg (α:=ℝ) j])
  unfold Profile.budget
  refine le_trans ?_ (pow_le_pow_right₀ ht (Nat.le_succ j))
  gcongr
  exact Nat.le_succ j

lemma divide : Valid P D k C F.shift (2*M) := by
  have hM := h.nonneg
  have hb (z) (hz : z ∈ P.region) : ‖F.shift.funOf z‖ ≤ 2*M*D.weight k (P.R z) := by
    have hh := norm_pos_iff.mpr (P.nz hz)
    have hv := D.weight_pos k (P.R z)
    simp only [Kernel.shift,norm_div,div_le_iff₀ hh]
    refine (h.bound _ hz).trans ?_
    rw [show 2*M*D.weight k (P.R z)*‖z‖ = (M*D.weight k (P.R z))*(2*‖z‖) by ring]
    exact le_mul_of_one_le_right (by positivity) ((P.big hz).trans (P.sizeR z))
  refine ⟨by positivity,h.size,h.shift,fun _ hz => (h.hol _ hz).div analyticAt_id (P.nz hz),hb,?_,?_⟩
  · rintro (_|i)
    · simp [Kernel.shift,hM]
    exact (h.coeff _).trans (mul_le_mul (by linarith) (h.grows _) (D.budget_nonneg h.pos _) (by positivity))
  intro j z hz
  have hh := D.near hz
  cases j with
  | zero => simpa using hb _ hh
  | succ i =>
    have ht := norm_pos_iff.mpr (P.nz hh)
    have hr := zero_lt_one.trans_le (P.big hh)
    have hu := D.weight_pos k (P.R z)
    have he := D.budget_nonneg h.pos i
    rw [Kernel.shift_error _ _ (P.nz hh),norm_div,div_eq_mul_inv]
    calc
      _ ≤ (M*D.cost k C i (P.R z))*(2/P.R z) :=
        mul_le_mul (h.error _ _ hz) (by rw [← one_div,div_le_div_iff₀ ht hr,one_mul]; exact P.sizeR z)
          (by positivity) (mul_nonneg hM (D.cost_nonneg h.pos hr.le _ _))
      _ = M*(D.weight k (P.R z)*D.budget C i*(2/P.R z)^(i+1)) := by unfold Profile.cost; rw [pow_succ]; ring
      _ ≤ _ := by unfold Profile.cost; gcongr; linarith; exact h.grows _

end Valid
end Hilbert16.Transfer.Sector

