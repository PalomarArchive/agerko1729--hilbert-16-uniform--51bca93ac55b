module

public import Hilbert16.Transfer.Annulus.Operator
public import Hilbert16.Transfer.Annulus.Legal

@[expose] public section

/-! Coefficient recursion for the first integral of the scalar
annular equation. -/

noncomputable section
namespace Hilbert16.Transfer.Sector.Annulus
open Set Filter Topology Function
variable {I Y : Type} {q Q z w : ℂ} {M b r s t x : ℝ} {σ : Bool}

namespace Law
variable (L : Law I) (p : Path I) (u : Act I) (o : Bool) (i : I)

def mult : Act I → ℝ
  | .add _ => -(L.degree p:ℝ)
  | .bend => -L.G.speed (L.level p)
  | .lower => -(logs p:ℝ)

def source (F : Kernel) := (F.times (L.G.mon (L.gain (L.level p) u))).scale (L.mult p u)

def parameter (L : Law I) (σ : Bool) : Path I → Kernel
  | [] => L.G.mon {}
  | (u,o)::p => L.G.send (L.next p u) (L.source p u (L.parameter σ p)) o (logBase u (logs p)) σ

def costAt := L.G.price (L.next p u) * (6*|L.mult p u|)
lemma costAt_nonneg : 0 ≤ L.costAt p u := mul_nonneg (L.G.price_pos _).le (by positivity)

def amount (L : Law I) : Path I → ℝ
  | [] => 1
  | (u,_)::p => L.costAt p u * L.amount p

lemma source_guard {F : Kernel} (h : L.G.Guard σ (L.level p) F M) :
    L.G.Guard σ (L.next p u) (L.source p u F) (6*|L.mult p u| * M) := by
  refine ((h.times (L.G.mon_guard _) (L.G.merge _ _)).scale _).enlarge ?_
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact le_of_eq (by ring)

lemma parameter_guard (σ : Bool) :
    L.G.Guard σ (L.level p) (L.parameter σ p) (L.amount p) := by
  induction p with
  | nil => exact L.G.mon_guard _
  | cons j p ih =>
    obtain ⟨u,o⟩ := j
    rw [amount,costAt,mul_assoc]
    exact L.G.guard_send _ _ _ _ (L.source_guard _ _ ih)

lemma amount_nonneg : 0 ≤ L.amount p := (L.parameter_guard p true).nonneg

lemma parameter_common (σ τ : Bool) : (L.parameter σ p).coeff = (L.parameter τ p).coeff := by
  induction p with
  | nil => rfl
  | cons j p ih =>
    obtain ⟨u,o⟩ := j
    rw [parameter,parameter]
    refine L.G.common _ _ _ _ ?_ σ τ
    simp only [source,Kernel.scale,Kernel.times,ih]

def scale := 20*(1+Root.Law.tax/L.G.s+L.G.fee)
lemma scales : 1 ≤ L.scale ∧ 12*Root.Law.tax/L.G.s ≤ L.scale ∧ 6*L.G.fee ≤ L.scale := by
  unfold scale
  have := L.G.fee_one
  have := div_nonneg (zero_le_one.trans Root.Law.tax_one) L.G.pos.le
  rw [mul_div_assoc]
  constructor
  · linarith
  constructor <;> linarith

lemma balanced_price (hb : (L.next p u).balanced) :
    6*L.G.price (L.next p u) ≤ L.scale*(1+L.extent ((u,o)::p)) := by
  rw [Grid.price,ite_eq_left hb,← mul_assoc]
  have ht := (L.size ((u,o)::p)).1
  have h : L.G.size (L.next p u) ≤ L.extent ((u,o)::p) := (Nat.le_add_right _ _).trans ht
  exact mul_le_mul L.scales.2.2 (by gcongr) (by positivity) (by linarith [L.scales.1])

lemma basic_price (hn : ¬(L.next p u).balanced) :
    6*L.G.price (L.next p u) ≤ L.scale := by
  rw [Grid.price,ite_eq_right hn,← mul_div_assoc]
  have := Root.Law.tax_one
  refine le_trans ?_ L.scales.2.1
  have := L.G.pos
  gcongr
  · norm_num
  exact L.G.gap _ hn

end Law
end Hilbert16.Transfer.Sector.Annulus
