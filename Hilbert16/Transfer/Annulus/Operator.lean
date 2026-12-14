module

public import Hilbert16.Transfer.Annulus.Path

@[expose] public section

/-! Propagation of a homogeneous kernel by either the lateral
inverse or the radial Euler primitive. -/

noncomputable section
namespace Hilbert16.Transfer.Sector.Annulus
open Set Filter Topology Function
variable {I Y : Type} {q Q z w : ℂ} {M b r s t x : ℝ} {σ : Bool}

namespace Grid
variable (G : Grid) (c : Charge) (F : Kernel) (o : Bool) (j : ℕ)

abbrev region (σ : Bool) := half σ G.reach
abbrev Guard (σ : Bool) (c : Charge) := Valid (G.region σ) (G.shape c) G.shift G.width

def mon := Kernel.mon (G.shape c).exp
lemma mon_guard : G.Guard σ c (G.mon c) 1 :=
  Valid.mon _ _ G.room.1 (by linarith [G.room.1,G.room.2])

def send (σ : Bool) :=
  if c.balanced then
    if o then (F.residue (G.shape c).exp).scale (↑(j+1:ℕ):ℂ)⁻¹ else F.int (G.shape c).exp
  else F.invert (G.region σ) (G.shape c).exp (G.speed c)

def fee := Real.exp 2*(1+margin G.s+6*G.shift)
lemma fee_large : Real.exp 2 ≤ G.fee := by
  unfold fee; refine le_mul_of_one_le_right (Real.exp_pos _).le ?_
  linarith [margin_pos G.pos,G.room.1,G.room.2]
lemma fee_one : 1 ≤ G.fee := (Real.one_le_exp (by norm_num)).trans G.fee_large

def price := if c.balanced then G.fee*(1+G.size c) else Root.Law.tax/|G.speed c|
lemma price_pos : 0 < G.price c := by
  have hf := G.fee_one
  have hg := Root.Law.tax_one
  unfold price; split_ifs with h
  · positivity
  exact div_pos (by linarith) (G.pos.trans_le (G.gap c h))

lemma factor : (G.shape c).factor G.shift G.s ≤ G.fee*(1+G.size c) := by
  have hh : (G.shape c).high ≤ G.size c := by
    have he := G.size_eq c
    have hs := mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) (G.size c)) G.small
    unfold Profile.size at he
    linarith [(G.shape c).fpos,(G.shape c).lpos]
  have hk : 0 ≤ G.shift := by linarith [G.room.1,G.room.2]
  have ht := margin_pos G.pos
  have hu := Nat.cast_nonneg (α:=ℝ) (G.size c)
  unfold fee Profile.factor
  rw [mul_assoc (Real.exp 2)]
  gcongr
  nlinarith

lemma guard_send (h : G.Guard σ c F M) :
    G.Guard σ c (G.send c F o j σ) (G.price c*M) := by
  unfold send price
  by_cases hc : c.balanced
  · simp only [ite_eq_left hc]
    have hh := (G.flat c hc).2
    cases o
    · exact (h.integrate (G.space c) G.room.2 hh).enlarge
        ((mul_le_mul_of_nonneg_left (G.factor c) h.nonneg).trans_eq (mul_comm _ _))
    have hr := h.residue (G.space c) G.room.2 hh
    refine (hr.scale _).enlarge ?_
    have ht : ‖(↑(j+1:ℕ):ℂ)⁻¹‖ ≤ 1 := by
      rw [norm_inv,Complex.norm_natCast]
      exact inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (by omega))
    refine (mul_le_of_le_one_left hr.nonneg ht).trans ?_
    rw [mul_comm M]
    exact mul_le_mul_of_nonneg_right (G.fee_large.trans (le_mul_of_one_le_right
      (by linarith [G.fee_one]) (by simp))) h.nonneg
  simp only [ite_eq_right hc]
  exact h.invert (G.steep c hc).1 (G.steep (σ:=σ) c hc).2

lemma common {E : Kernel} (h : F.coeff=E.coeff) (σ τ : Bool) :
    (G.send c F o j σ).coeff=(G.send c E o j τ).coeff := by
  unfold send
  split_ifs
  · funext n; simp only [Kernel.scale,Kernel.residue,Kernel.take,h]
  · simp only [Kernel.int,Kernel.raw,h]
  funext n
  change F.response _ _ n = E.response _ _ n
  induction n with
  | zero => simp [Kernel.response,h]
  | succ n ih => rw [Kernel.response,Kernel.response,h,ih]

end Grid
end Hilbert16.Transfer.Sector.Annulus
