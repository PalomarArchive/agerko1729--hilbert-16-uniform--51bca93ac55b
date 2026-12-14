module

public import Hilbert16.Transfer.Root.Endpoint

@[expose] public section

/-! The three types of sectorial rows needed in the
implicit endpoint equation. -/

noncomputable section
namespace Hilbert16.Transfer.Sector.Root
open Set Filter Topology Function
variable {I Y : Type} {q Q z w : ℂ} {M b r s t x : ℝ} {σ : Bool}

open Law

inductive Role where
  | value | integral | log
  deriving DecidableEq

namespace Role
variable (L : Law I) (b : ℝ) (k : Role) (p : Twig I)

def stem : Site I := ⟨L,1,1,0,0,true,b⟩

def K (σ : Bool) : Role → Twig I → Kernel
  | .value,p => L.parameter σ b p
  | .integral,.force i p => ({stem L b with side:=σ}:Site I).intLaw (i,p)
  | .log,.force i p => ({stem L b with side:=σ}:Site I).resLaw (i,p)
  | _,_ => blank

def cost := amount p*(L.extent p+1)*Site.extra L.s
lemma cheap : amount p ≤ cost L p := by
  have ht := amount_pos p
  have hh := margin_pos L.pos
  have he : 1 ≤ Site.extra L.s := one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num)) (by linarith)
  exact (le_mul_of_one_le_right ht.le (le_add_of_nonneg_left (Nat.cast_nonneg _))).trans
    (le_mul_of_one_le_right (by positivity) he)

lemma guard (σ : Bool) : L.Guard σ b (L.level p) (K L b σ k p) (cost L p) := by
  have hr := (L.zero_guard (σ:=σ) (b:=b) (L.level p)).enlarge ((amount_pos p).le.trans (cheap L p))
  cases k with
  | value => exact (L.parameter_guard _ _ p).enlarge (cheap L p)
  | integral =>
    cases p with
    | seed | alter | branch => exact hr
    | force i p => exact ({stem L b with side:=σ}:Site I).int_guard (i,p)
  | log =>
    cases p with
    | seed | alter | branch => exact hr
    | force i p => exact ({stem L b with side:=σ}:Site I).res_guard (i,p)

lemma common (σ : Bool) : (K L b σ k p).coeff = (K L b true k p).coeff := by
  cases k with
  | value => exact L.parameter_common σ true b p
  | integral =>
    cases p with
    | seed | alter | branch => rfl
    | force i p =>
      simp only [K,Site.intLaw,Kernel.int,Kernel.raw,Site.shapeAt,Site.driftLaw,stem,L.resonance_common σ true b i p]
  | log =>
    cases p with
    | seed | alter | branch => rfl
    | force i p =>
      funext j
      simp only [K,Site.resLaw,Kernel.residue,Kernel.take,Site.shapeAt,Site.driftLaw,stem,L.resonance_common σ true b i p]

def offset : Role → ℕ | .log => 1 | _ => 0
def index := (L.level p).1-k.offset
lemma high : (L.shape (L.level p)).high ≤ L.s*index L k p+1 := by
  have hh : (L.level p).1 ≤ index L k p + 1 := by unfold index; cases k <;> simp [offset]; omega
  change L.s*(L.level p).1 ≤ _
  have hu := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ).mpr hh) L.pos.le
  rw [Nat.cast_add,Nat.cast_one] at hu
  linarith [L.small]
lemma index_le : index L k p ≤ L.extent p := by unfold index; have := (L.size_est p).2.2; omega
lemma no_log (σ : Bool) (hp : (L.level p).1=0) (w : ℂ) : (K L b σ .log p).funOf w=0 := by
  cases p with
  | seed | alter | branch => rfl
  | force i p => exact ({stem L b with side:=σ}:Site I).positive_res (i,p) hp

end Role
end Hilbert16.Transfer.Sector.Root

