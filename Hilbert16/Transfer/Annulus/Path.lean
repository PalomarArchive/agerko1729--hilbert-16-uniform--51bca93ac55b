module

public import Hilbert16.Transfer.Annulus.Grid

@[expose] public section

/-! Unary recursion for the first integral. At equal fast charges
the primitive may emit a logarithm. Differentiating an old logarithm
on a regular branch consumes a unit of its degree. -/

noncomputable section
namespace Hilbert16.Transfer.Sector.Annulus
open Set Filter Topology Function
variable {I Y : Type} {q Q z w : ℂ} {M b r s t x : ℝ} {σ : Bool}


structure Law (I : Type) where
  G : Grid
  pitch : I → Charge
  order : I → ℕ
  pos : ∀ i,0 < (pitch i).count
  first : ∀ i,(pitch i).a ≤ 2*G.K*(pitch i).left
  last : ∀ i,(pitch i).b ≤ 2*G.K*(pitch i).right
  noUp : ∀ i,(pitch i).up=0
  noDown : ∀ i,(pitch i).down=0

inductive Act (I : Type) where
  | add (i : I)
  | bend
  | lower

abbrev Step (I : Type) := Act I × Bool
abbrev Path (I : Type) := List (Step I)

def plain : Path I → Bool
  | [] => false
  | (_,b)::_ => !b

def orders : Path I → ℕ
  | [] => 0
  | (.add _,_)::p => orders p+1
  | _::p => orders p

def drops : Path I → ℕ
  | [] => 0
  | (.lower,_)::p => drops p+1
  | _::p => drops p

def logBase : Act I → ℕ → ℕ
  | .lower,d => d-1
  | _,d => d

def logs : Path I → ℕ
  | [] => 0
  | (u,o)::p => logBase u (logs p)+(if o then 1 else 0)

namespace Law
variable (L : Law I) (p : Path I) (u : Act I) (o : Bool) (i : I)

def degree (L : Law I) : Path I → ℕ
  | [] => 1
  | (.add i,_)::p => L.order i+(L.degree p-1)
  | _::p => L.degree p

def gain (c : Charge) : Act I → Charge
  | .add i => if (c.plus (L.pitch i)).balanced then {(L.pitch i) with up:=1} else L.pitch i
  | .bend => {low:=L.G.D}
  | .lower => if c.balanced then {} else {down:=1}

def level (L : Law I) : Path I → Charge
  | [] => {}
  | (u,_)::p => let c := L.level p; c.plus (L.gain c u)

abbrev next := (L.level p).plus (L.gain (L.level p) u)
abbrev balanced := (L.level p).balanced

lemma balance_add : (L.next p (.add i)).balanced ↔ ((L.level p).plus (L.pitch i)).balanced := by
  simp only [next,gain]
  split_ifs <;> rfl
lemma balance_bend : (L.next p .bend).balanced ↔ L.balanced p := by simp [next,gain,balanced,Charge.balanced,Charge.plus]
lemma balance_lower : (L.next p .lower).balanced ↔ L.balanced p := by
  simp only [next,gain]
  split_ifs <;> simp [balanced,Charge.balanced,Charge.plus]

def legal : Act I → Prop
  | .add _ => True
  | .bend => ¬L.balanced p
  | .lower => plain p ∧ 0 < logs p

def Good (L : Law I) : Path I → Prop
  | [] => True
  | (u,o)::p => L.Good p ∧ L.legal p u ∧ (o=true → (L.next p u).balanced)

def cost (i : I) := 1+L.G.D+L.G.size (L.pitch i)+(L.pitch i).count+L.order i
def price : Act I → ℕ
  | .add i => L.cost i
  | _ => 1+L.G.D

def extent (L : Law I) : Path I → ℕ
  | [] => 0
  | (u,_)::p => L.extent p + L.price u

lemma price_pos : 0 < L.price u := by cases u <;> simp [price,cost]
lemma gain_size : L.G.size (L.gain (L.level p) u) + (L.gain (L.level p) u).count ≤ L.price u := by
  cases u with
  | add i =>
    simp only [gain,price,cost]
    split_ifs <;> simp only [Grid.size,Charge.count,L.noUp,L.noDown,add_zero,mul_zero,mul_one] <;> omega
  | bend => simp [gain,price,Grid.size,Charge.count]
  | lower => unfold gain; split_ifs <;> simp [price,Grid.size,Charge.count]

lemma size : L.G.size (L.level p)+(L.level p).count ≤ L.extent p ∧
    L.degree p ≤ 1+L.extent p ∧ p.length ≤ L.extent p := by
  induction p with
  | nil => simp [level,Grid.size,Charge.count,extent,degree]
  | cons j p ih =>
    obtain ⟨u,o⟩ := j
    simp only [level,extent,Grid.size_plus,Charge.count_plus,List.length_cons]
    have ha := L.gain_size p u
    have hp := L.price_pos u
    refine ⟨by omega,?_,by omega⟩
    cases u <;> simp only [price,cost,degree] <;> omega

end Law
end Hilbert16.Transfer.Sector.Annulus
