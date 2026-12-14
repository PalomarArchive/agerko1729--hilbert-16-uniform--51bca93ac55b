module

public import Hilbert16.Transfer.Sector.Kernel

@[expose] public section

/-! Product envelopes. Combining opposite fast charges
allows some additional positive powers to be smoothed. -/

noncomputable section
namespace Hilbert16.Transfer.Sector
open Set Filter Topology Metric
variable {f g : ℂ → ℂ} {z w v : ℂ} {Ω : Set ℂ} {M a b t x : ℝ}

namespace Profile
variable {P : Plane} {D : Profile} {k C r s u : ℝ}

variable {A B : Profile}

def empty : Profile := ⟨0,0,0,le_rfl,le_rfl,le_rfl⟩
def add (A B : Profile) : Profile :=
  ⟨A.high+B.high,A.low+B.low,A.fast+B.fast,add_nonneg A.hpos B.hpos,
    add_nonneg A.lpos B.lpos,add_nonneg A.fpos B.fpos⟩

structure Merge (A B D : Profile) : Prop where
  high : A.high+B.high ≤ D.high
  low : A.low+B.low = D.low
  total : A.high+B.high+A.fast+B.fast = D.high+D.fast

lemma merge_add (A B : Profile) : Merge A B (A.add B) := ⟨le_rfl,rfl,add_assoc _ _ _⟩

namespace Merge
variable (h : Merge A B D)
include h

lemma flip : Merge B A D := ⟨by linarith [h.high],by linarith [h.low],by linarith [h.total]⟩
lemma size_eq : A.size+B.size = D.size := by unfold size; linarith [h.low,h.total]
lemma exp_eq : A.exp+B.exp = D.exp := by unfold exp; linarith [h.low,h.total]
lemma raised : A.high ≤ D.high := (le_add_of_nonneg_right B.hpos).trans h.high
lemma far (hk : 0 ≤ k) (hz : z ∈ (D.far P k).region) : z ∈ (A.far P k).region :=
  (P.raised _).mpr ⟨D.near hz,(mul_le_mul_of_nonneg_left (add_le_add_left h.raised _) hk).trans_lt ((P.raised _).mp hz).2⟩

lemma weight_le (hk : 0 ≤ k) (hr : 0 < r) :
    A.weight k r * B.weight k r ≤ D.weight k r := by
  let H := Real.log (4*D.shift k r)
  let L := Real.log (2/r)
  let F := Real.log (4*r)
  have hh : F ≤ H := Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
  have hp (T : Profile) (ht : T.high ≤ D.high) : T.heat k r ≤ T.high*H + T.low*L + T.fast*F := by
    have ha := T.shift_pos k hr
    have hu : T.shift k r ≤ D.shift k r := max_le_max le_rfl (mul_le_mul_of_nonneg_left ht hk)
    have := T.hpos
    unfold heat H L F
    gcongr
  rw [weight,weight,weight,← Real.exp_add,Real.exp_le_exp]
  refine (add_le_add (hp _ h.raised) (hp _ h.flip.raised)).trans ?_
  change _ ≤ D.high*H+D.low*L+D.fast*F
  have hl := congrArg (fun t => t*L) h.low
  have hv := congrArg (fun t => t*F) h.total
  linarith only [hl,hv,mul_le_mul_of_nonneg_right h.high (sub_nonneg.mpr hh)]

lemma triangle (hC : 0 ≤ C) (i j : ℕ) :
    A.budget C i * B.budget C j ≤ ((1/2:ℝ)^i+(1/2:ℝ)^j)*D.budget C (i+j) := by
  have ht (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (i j : ℕ) (h : a ≤ b) :
      a^i*b^j ≤ (1/2:ℝ)^i*(a+b)^(i+j) := by
    rw [pow_add,← mul_assoc,← mul_pow]
    gcongr <;> linarith
  let x := C*(A.size+i)
  let y := C*(B.size+j)
  have hx := mul_nonneg hC (add_nonneg A.size_pos (Nat.cast_nonneg i))
  have hy := mul_nonneg hC (add_nonneg B.size_pos (Nat.cast_nonneg j))
  have hu : C*(D.size+↑(i+j))=x+y := by rw [← h.size_eq,Nat.cast_add]; unfold x y; ring
  unfold budget
  rw [hu]
  change x^i*y^j ≤ _
  have hv := pow_nonneg (show 0 ≤ x+y from add_nonneg hx hy) (i+j)
  rcases le_total x y with h|h
  · exact (ht x y hx hy i j h).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hv)
  rw [mul_comm (x^i)]
  refine (ht y x hy hx j i h).trans ?_
  rw [add_comm y,add_comm j]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hv

lemma costs (hk : 0 ≤ k) (hC : 0 ≤ C) (hr : 0 < r) (i j : ℕ) :
    A.cost k C i r * B.cost k C j r ≤ ((1/2:ℝ)^i+(1/2:ℝ)^j)*D.cost k C (i+j) r := by
  have hp := mul_le_mul (h.weight_le hk hr) (h.triangle hC i j)
    (mul_nonneg (A.budget_nonneg hC i) (B.budget_nonneg hC j)) (D.weight_pos _ _).le
  have ht := mul_le_mul_of_nonneg_right hp (pow_nonneg (by positivity : 0 ≤ 2/r) (i+j))
  unfold cost
  convert ht using 1 <;> ring

end Merge
end Profile
end Hilbert16.Transfer.Sector

