module

public import Hilbert16.Transfer.Root.Recursion

@[expose] public section

/-! Evaluation of the linearizing coordinate and its
resonant rate along a trajectory. -/

noncomputable section
namespace Hilbert16.Transfer.Sector.Root
open Set Filter Topology Function
variable {I Y : Type} {q Q z w : ℂ} {M b r s t x : ℝ} {σ : Bool}

namespace Law
variable (L : Law I) {i : I} {v u : Pitch} {n : ℕ} {p r' : Twig I} {F : Kernel}


def base (q Q : ℂ) (v : Pitch) := power (L.s*v.2) q / power (L.s*v.1) Q

lemma base_add (q Q : ℂ) (v u : Pitch) : L.base q Q (v+u) = L.base q Q v*L.base q Q u := by
  simp only [base,Prod.fst_add,Prod.snd_add,Nat.cast_add,mul_add,power_add,div_mul_div_comm]

lemma base_D (hq : q ≠ 0) : L.base q Q (0,L.D)=q := by simp [base,L.unit,power_one hq]
lemma negative (hw : w ≠ 0) : (L.scaleTerm (0,L.D)).funOf w = 1/w := by
  simp only [scaleTerm,Kernel.mon,shape,Profile.exp,Nat.cast_zero,mul_zero,add_zero,L.unit,power_sub,power_zero,power_one hw]

end Law

def amp (g : I → ℂ) (d : ℂ) : Twig I → ℂ
  | .seed => 1
  | .alter p => d*amp g d p
  | .force i p => g i*amp g d p
  | .branch i p r => g i*amp g d p*amp g d r

structure Site (I : Type) where
  L : Law I
  q : ℂ
  Q : ℂ
  δ : ℂ
  g : I → ℂ
  side : Bool
  b : ℝ

namespace Site
variable (A : Site I) (p v : Twig I) (i : I)
open Law

abbrev P := half A.side A.b

def u (p : Twig I) := amp A.g A.δ p * A.L.base A.q A.Q (A.L.level p)
def a (i : I) := A.g i * A.L.base A.q A.Q (A.L.pitch i)
def coeff (p : Twig I) (w : ℂ) := A.u p * (A.L.parameter A.side A.b p).funOf w
def term (p : Twig I) (w z : ℂ) := A.coeff p w * z^A.L.degree p
def part (i : I) (w : ℂ) := A.a i * (A.L.scaleTerm (A.L.pitch i)).funOf w
def rate (i : I) (p : Twig I) (w : ℂ) := A.u (.force i p) * (A.L.resonance A.side A.b i p).funOf w
def sharp (p : Twig I) (w z : ℂ) := A.L.degree p * A.coeff p w * z^(A.L.degree p - 1)
def force (i : I) (w z : ℂ) := A.part i w * z^A.L.order i

@[simp] lemma coeff_seed (w : ℂ) : A.coeff .seed w = 1 := by
  simp [coeff,u,amp,level,parameter,scaleTerm,Kernel.mon,base,shape,Profile.exp]

@[simp] lemma term_seed (w z : ℂ) : A.term .seed w z = z := by simp [term,degree]

lemma u_alter (hq : A.q ≠ 0) : A.u (.alter p) = (A.δ*A.q)*A.u p := by
  rw [u,amp,level,A.L.base_add,A.L.base_D hq,u]; ring
lemma u_force : A.u (.force i p) = A.a i*A.u p := by
  rw [u,amp,level,A.L.base_add,a,u]; ring
lemma u_branch : A.u (.branch i p v) = A.a i*A.u p*A.u v := by
  rw [u,amp,level,A.L.base_add,A.L.base_add,a,u,u]; ring

lemma rate_eq (w) : A.rate i p w = A.L.rank i p * A.part i w * A.coeff p w := by
  rw [rate,u_force]
  simp only [resonance,Kernel.scale,Kernel.times,Pi.mul_apply,part,coeff]
  ring

lemma coeff_null (hn : A.L.degree p=1) (hp : p ≠ .seed) (w) : A.coeff p w = 0 := by
  unfold coeff
  cases p with
  | seed => exact (hp rfl).elim
  | alter p => change A.L.degree p=1 at hn; simp [parameter,release,hn,blank]
  | force i p => simp [parameter,release,hn,blank]
  | branch i p q => change A.L.degree q=1 at hn; simp [parameter,release,hn,blank]

def drift (A : Site I) (p : Twig I) (w : ℂ) :=
  match p with
  | .seed => 0
  | .alter p => -(A.L.speed (A.L.degree p):ℂ)*(A.δ*A.q)*A.coeff p w
  | .force i p => -(A.L.degree p:ℂ)*A.part i w*A.coeff p w + A.rate i p w
  | .branch i p v => if A.L.degree v=1 then 0 else A.rate i p w*A.coeff v w

end Site
end Hilbert16.Transfer.Sector.Root

