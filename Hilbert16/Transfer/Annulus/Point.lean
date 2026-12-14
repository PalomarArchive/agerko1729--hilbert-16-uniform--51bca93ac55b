module

public import Hilbert16.Transfer.Annulus.Index

@[expose] public section

/-! Uniform majorants retaining the cutoff and damping
on a fixed physical contour. -/

noncomputable section
namespace Hilbert16.Transfer.Sector.Annulus
open Set Filter Topology Function
variable {I Y : Type} {q Q z w : ℂ} {M b r s t x : ℝ} {σ : Bool}

namespace Site
variable (A : Site I) (p : Path I) (u : Act I) (o : Bool) (i : I)
open scoped Classical
variable {k n : ℕ} {κ ε μ : ℝ}

variable (B : Budget A.L ε μ)

def light (p : Path I) := if p=[] then 1 else ε
def allowance (k : ℕ) := A.L.priceK k*B.T^k*Real.exp (extra A.G k*A.size)
lemma allowance_pos (k : ℕ) : 0 < A.allowance B k := by
  have ht := B.ticket_one
  have hh := A.L.priceK_pos k
  unfold allowance Budget.T; positivity

def cap (k : ℕ) (p : Path I) := A.allowance B k*B.weight p
lemma cap_pos : 0 ≤ A.cap B k p := mul_nonneg (A.allowance_pos B k).le (B.weight_nonneg _)
lemma caps : Summable (A.cap B k) := B.paid.1.mul_left _
lemma total : ∑' p,A.cap B k p ≤ 2*A.allowance B k := by
  unfold cap
  rw [tsum_mul_left,mul_comm 2]
  exact mul_le_mul_of_nonneg_left B.paid.2 (A.allowance_pos B _).le

structure Point (A : Site I) (B : Budget A.L ε μ) (κ : ℝ) (w z : ℂ) : Prop extends A.Range w where
  first : 1 ≤ κ
  last : κ ≤ 2*‖A.Q‖
  state : ‖z‖ ≤ 1
  ready : B.Ready A.g A.δ
  rich : A.L.loss+100 ≤ μ

lemma core_eq (w : ℂ) : A.core p w =
    A.tag p*A.tone (A.L.level p) w*(A.L.parameter A.σ p).unit (A.L.shape p).exp w := by
  unfold core tone Kernel.unit Law.shape G
  field_simp [power_nz]

namespace Point
variable {A B} (h : A.Point B κ w z) {l r : ℕ}
include h

omit h in
lemma light_bounds (_h : A.Point B κ w z) : 0 ≤ light (ε:=ε) p ∧ light (ε:=ε) p ≤ 1 := by
  unfold light; split_ifs
  · exact ⟨zero_le_one,le_rfl⟩
  exact ⟨B.pos.le,B.small⟩

lemma payable (hp : A.L.Good p) (hk : (A.L.level p).common ≤ k) :
    ‖A.tag p‖*Real.exp (μ*A.L.extent p) ≤ light (ε:=ε) p*(B.T^k*B.weight p) := by
  have ht := h.ready.fit p hp
  refine le_trans (b:=light (ε:=ε) p*B.total p) ?_
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ B.ticket_one (A.L.finite_budget p hp k hk).2.2.2) (B.weight_nonneg p)) (h.light_bounds p).1)
  unfold light; split_ifs with he
  · rw [one_mul]; exact ht.1
  exact ht.2 he

lemma mask (hp : A.L.Good p) (hk : (A.L.level p).common ≤ k) (hs : Saving (A.L.level p) k l r)
    (hn : n ≤ k) (hu : (A.L.index p:ℝ) < κ) :
    A.L.length p*‖A.core p w‖*‖A.log w‖^n*Real.exp (A.save w l r + A.L.index p) ≤
      light (ε:=ε) p*A.cap B k p := by
  let d := (A.L.extent p:ℝ)
  have ht := h.toRange.weighted (A.part p k hk) hs (hu.le.trans h.last) hn
  have hw := A.L.unit_bound p k hp hk h.side
  have hi : (A.L.index p:ℝ) ≤ d := Nat.cast_le.mpr (A.L.limits p).1
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hv := A.L.priceK_pos k
  have he : A.L.length p ≤ Real.exp d := by unfold Law.length d; linarith [Real.add_one_le_exp (A.L.extent p)]
  rw [core_eq,norm_mul,norm_mul,Real.exp_add]
  calc
    _ ≤ Real.exp d*(‖A.tag p‖*‖A.tone (A.L.level p) w‖*
        (A.L.priceK k*Real.exp (A.L.loss*d)*growth A.G.s (A.L.index p) w))*‖A.log w‖^n*
        (Real.exp (A.save w l r)*Real.exp d) := by have : 0 < growth A.G.s (A.L.index p) w := Real.exp_pos _; gcongr
    _ = ‖A.tag p‖*A.L.priceK k*Real.exp ((A.L.loss+2)*d) *
        (‖A.tone (A.L.level p) w‖*growth A.G.s (A.L.index p) w*‖A.log w‖^n*Real.exp (A.save w l r)) := by
      rw [show (A.L.loss+2)*d=A.L.loss*d+d+d by ring,Real.exp_add,Real.exp_add]; ring
    _ ≤ ‖A.tag p‖*A.L.priceK k*Real.exp ((A.L.loss+2)*d)*Real.exp (4*d+extra A.G k*A.size) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ ≤ ‖A.tag p‖*Real.exp (μ*d)*(A.L.priceK k*Real.exp (extra A.G k*A.size)) := by
      rw [Real.exp_add (4*d)]
      have hh : Real.exp ((A.L.loss+2)*d)*Real.exp (4*d) ≤ Real.exp (μ*d) := by
        rw [← Real.exp_add,Real.exp_le_exp]; nlinarith [h.rich]
      linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ ‖A.tag p‖*A.L.priceK k*Real.exp (extra A.G k*A.size) by positivity)]
    _ ≤ _ := (mul_le_mul_of_nonneg_right (h.payable p hp hk) (by positivity)).trans_eq (by unfold cap allowance; ring)

end Point
end Site
end Hilbert16.Transfer.Sector.Annulus
