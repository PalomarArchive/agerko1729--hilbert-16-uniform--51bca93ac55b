module

public import Hilbert16.Transfer.Clusters.Budget

@[expose] public section

/-! The backward transport expansion for a scalar equation. Inserting
a letter differentiates the current monomial of the state. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}

structure Mode (L : Letters I) where
  g : I → ℂ
  c : ℂ
  z : ℂ

namespace Mode
variable {L : Letters I} (S : Mode L)

def letter (i : I) (t : ℂ) :=
  S.g i * Complex.exp (-value (L.left i) S.c*t) * Complex.exp (-value (L.right i) S.c*(S.z-t))

def factor (w : List I) (t : ℂ) := L.coeff S.g w * Complex.exp (-value (L.charge w) S.c*t)
def gain (w : List I) (t : ℂ) := S.factor w t * kernel (L.costs w) (S.c,S.z-t)
def debit (w : List I) (t : ℂ) := S.factor w t * kernel (L.rest w) (S.c,S.z-t)
def read (w : List I) (t u : ℂ) := S.gain w t * u^L.order w
def loss (w : List I) (t u : ℂ) := S.debit w t * u^L.order w
def deriv (w : List I) (t u : ℂ) := S.gain w t * (L.order w:ℂ) * u^(L.order w-1)
def endpt (u : ℂ) := ∑' w, S.read w 0 u

@[simp] lemma loss_nil (t u) : S.loss [] t u = 0 := by simp [loss,debit,Letters.rest,kernel]

lemma terminal (w : List I) (u : ℂ) : S.read w S.z u = if w=[] then u else 0 := by
  cases w with
  | nil => simp [read,gain,factor,Letters.order,Letters.charge,Letters.costs,Letters.rest,Letters.coeff]
  | cons i w => simp [read,gain,Letters.costs,Letters.rest]

lemma initial (w : List I) (u : ℂ) :
    S.read w 0 u = L.coeff S.g w * kernel (L.costs w) (S.c,S.z) * u^L.order w := by
  simp [read,gain,factor]

theorem cancellation (i : I) (w : List I) (t u : ℂ) :
    S.loss (i::w) t u = S.deriv w t u * (S.letter i t * u^L.degree i) := by
  simp only [loss,debit,deriv,gain,letter,factor,Letters.rest,Letters.charge_cons,Letters.coeff,
    Letters.order,value_add,neg_add_rev,add_mul,Complex.exp_add,pow_add,shift,Letters.costs]
  ring

lemma gain_deriv (w : List I) (t : ℂ) : HasDerivAt (S.gain w)
    ((L.order w:ℂ)*value L.damp S.c*S.gain w t-S.debit w t) t := by
  have he := (differential (L.lead w) (L.rest w) S.c (S.z-t)).comp_of_eq t ((hasDerivAt_id' t).const_sub S.z) rfl
  have hf := (((hasDerivAt_id' t).const_mul (-value (L.charge w) S.c)).cexp).const_mul (L.coeff S.g w)
  have hh : value (L.lead w) S.c = (L.order w:ℂ)*value L.damp S.c + value (L.charge w) S.c := by
    change linear S.c (L.order w • L.damp + L.charge w) = _
    rw [map_add,map_nsmul,nsmul_eq_mul]
    rfl
  refine (hf.mul he).congr_deriv ?_
  simp only [Function.comp_apply,hh,gain,debit,factor,Letters.costs]
  ring

lemma read_deriv {f : ℝ → ℂ} {t : ℝ} {v : ℂ} (hd : HasDerivAt f (v-value L.damp S.c*f t) t) (w : List I) :
    HasDerivAt (fun t : ℝ => S.read w t (f t)) (S.deriv w t (f t)*v - S.loss w t (f t)) t := by
  have he := (S.gain_deriv w t).comp_of_eq t (ofReal_deriv t) rfl
  refine (he.mul (hd.pow (L.order w))).congr_deriv ?_
  simp only [Function.comp_apply,Pi.pow_apply,loss,deriv]
  cases L.order w with
  | zero => simp
  | succ n => simp only [Nat.add_sub_cancel,pow_succ]; ring

end Mode
end Hilbert16.Transfer.Cluster

