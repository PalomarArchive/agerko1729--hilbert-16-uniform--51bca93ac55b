module

public import Hilbert16.Insertion.TangentLeaf

@[expose] public section

/-! A signed fraction with a bounded numerator and an explicit
monomial denominator. The latter is tracked before differentiation. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.GraphRules
open Elimination Box Flags
variable {K : GraphRules} {B : Chart}

structure Fraction (K : GraphRules) (B : Chart) where
  num : B.Scalar
  leaf : K.Leaf B num
  order : Exponent B.n
  nonneg : 0 ≤ order

namespace Fraction
variable (f g : K.Fraction B)

abbrev den := B.W.monomial f.order
def read := f.num / f.den

theorem denom : K.Leaf B f.den := Leaf.weight f.leaf.signed f.nonneg
theorem signed : K.Signed B f.read := f.leaf.signed.normalize f.order

def mkLeaf {a : B.Scalar} (h : K.Leaf B a) : K.Fraction B := ⟨a,h,0,le_rfl⟩
theorem mkLeaf_eq {a : B.Scalar} (h : K.Leaf B a) : (mkLeaf h).read = a := by
  simp only [read,den,mkLeaf,B.W.one,div_one]

def add : K.Fraction B :=
  ⟨_,(f.leaf.mul g.denom).add (g.leaf.mul f.denom),f.order+g.order,add_nonneg f.nonneg g.nonneg⟩

def mul : K.Fraction B :=
  ⟨_,f.leaf.mul g.leaf,f.order+g.order,add_nonneg f.nonneg g.nonneg⟩

def divide (a : Exponent B.n) (h : 0 ≤ a) : K.Fraction B :=
  ⟨_,f.leaf,f.order+a,add_nonneg f.nonneg h⟩

theorem add_eq : (f.add g).read = f.read + g.read := by
  funext z
  simp only [read,den,add,B.W.add,Pi.div_apply,Pi.mul_apply,Pi.add_apply]
  field_simp [(B.W.pos f.order z).ne',(B.W.pos g.order z).ne']

theorem mul_eq : (f.mul g).read = f.read * g.read := by
  funext z
  simp only [read,den,mul,B.W.add,Pi.div_apply,Pi.mul_apply,div_mul_div_comm]

theorem divide_eq (a : Exponent B.n) (h : 0 ≤ a) : (f.divide a h).read = B.W.normalize a f.read := by
  funext z
  simp only [read,den,divide,B.W.add,Scales.normalize,Pi.div_apply,Pi.mul_apply,div_div]

variable {ι : Type*} {l : Filter ι} (L : Floor l) (z : ι → B.box.X × B.box.Y)

def Visible := L.Visible (f.den ∘ z)

theorem Visible.of_add {a b : Exponent B.n} (h : L.Visible (B.W.monomial a ∘ z))
    (k : L.Visible (B.W.monomial b ∘ z)) : L.Visible (B.W.monomial (a+b) ∘ z) := by
  rw [B.W.add]
  exact h.mul k

variable {L z f g}

theorem Visible.leaf {a : B.Scalar} (h : K.Leaf B a) : (mkLeaf h).Visible L z := by
  rw [Visible,den,mkLeaf,B.W.one]
  exact Floor.visible_of_limit tendsto_const_nhds one_ne_zero

theorem Visible.add (h : f.Visible L z) (k : g.Visible L z) : (f.add g).Visible L z :=
  Visible.of_add L z h k

theorem Visible.mul (h : f.Visible L z) (k : g.Visible L z) : (f.mul g).Visible L z :=
  Visible.of_add L z h k

theorem Visible.divide (h : f.Visible L z) {a : Exponent B.n} (ha : 0 ≤ a)
    (hv : L.Visible (B.W.monomial a ∘ z)) : (f.divide a ha).Visible L z :=
  Visible.of_add L z h hv

end Fraction
end Hilbert16.Insertion.GraphRules
