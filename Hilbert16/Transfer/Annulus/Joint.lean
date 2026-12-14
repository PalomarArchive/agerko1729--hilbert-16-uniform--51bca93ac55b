module

public import Hilbert16.Transfer.Annulus.Site

@[expose] public section

/-! Grouping two outputs of each common-charge primitive
before differentiating on a trajectory. -/

noncomputable section
namespace Hilbert16.Transfer.Sector.Annulus
open Set Filter Topology Function
variable {I Y : Type} {q Q z w : ℂ} {M b r s t x : ℝ} {σ : Bool}

namespace Site
variable (A : Site I) (p : Path I) (u : Act I) (o : Bool) (i : I)
open scoped Classical

def tag (p : Path I) := amp A.g A.δ p
def core (p : Path I) (w : ℂ) := A.tag p * A.factor (A.L.level p) w * (A.L.parameter A.σ p).funOf w
def value (p : Path I) (w : ℂ) := A.core p w * (A.log w)^logs p
def term (p : Path I) (w z : ℂ) := A.value p w * z^A.L.degree p
def sharp (p : Path I) (w z : ℂ) := A.value p w * A.L.degree p * z^(A.L.degree p-1)
def bend (p : Path I) (w z : ℂ) := A.G.speed (A.L.level p)*(A.δ*A.q/w)*A.term p w z
def lower (p : Path I) (w z : ℂ) :=
  if plain p then A.core p w*logs p*(A.log w)^(logs p-1)/w*z^A.L.degree p else 0
def incoming (p : Path I) (u : Act I) (w z : ℂ) :=
  match u with
  | .add i => A.sharp p w z*A.drive i w z
  | .bend => A.bend p w z
  | .lower => A.lower p w z

def mix (g : Path I → ℂ) := g ((u,false)::p) + if (A.L.next p u).balanced then g ((u,true)::p) else 0
def joint (w : ℂ) := A.mix p u fun p => A.value p w
abbrev n := A.L.degree ((u,false)::p)
abbrev c := A.L.next p u
abbrev j := logBase u (logs p)
abbrev src := A.L.source p u (A.L.parameter A.σ p)
def base (w : ℂ) := A.tag ((u,false)::p)*A.factor (A.c p u) w

@[simp] lemma tag_cons : A.tag ((u,o)::p) = consume A.g A.δ u * A.tag p := rfl
@[simp] lemma core_empty (w : ℂ) : A.core [] w=1 := by
  simp [core,tag,amp,Law.level,Law.parameter,Grid.mon,Grid.exponent,Kernel.mon,Grid.first,Grid.last]
@[simp] lemma term_empty (w z : ℂ) : A.term [] w z=z := by simp [term,value,Law.degree,logs]
lemma n_eq : A.L.degree ((u,o)::p)=A.n p u := by cases u <;> rfl

lemma joint_eq (w : ℂ) :
    A.joint p u w = A.base p u w * A.G.together (A.c p u) (A.src p u) (j p u) A.σ A.q w := by
  unfold joint mix Grid.together Grid.supplement
  change _ + (if (A.c p u).balanced then _ else 0)=_
  split_ifs <;> simp only [value,core,Law.level,Law.parameter,logs,Bool.false_eq_true,↓reduceIte,
    Nat.add_zero,Grid.main,c,src,j,base,tag_cons,log,Law.next] <;> ring

lemma mix_term (w z : ℂ) : A.mix p u (fun l => A.term l w z) = A.joint p u w*z^A.n p u := by
  unfold term joint mix
  simp only [A.n_eq p u true]; split_ifs <;> ring
lemma mix_sharp (w z : ℂ) : A.mix p u (fun l => A.sharp l w z) = A.joint p u w*A.n p u*z^(A.n p u-1) := by
  unfold sharp joint mix
  simp only [A.n_eq p u true]; split_ifs <;> ring
lemma mix_bend (w z : ℂ) : A.mix p u (fun l => A.bend l w z) =
    A.G.speed (A.c p u)*(A.δ*A.q/w)*A.joint p u w*z^A.n p u := by
  unfold bend term joint mix
  simp only [Law.level,c,Law.next]
  simp only [A.n_eq p u true]; split_ifs <;> ring

lemma mix_lower (w z : ℂ) : A.mix p u (fun l => A.lower l w z) =
    A.base p u w*A.G.leftOver (A.c p u) (A.src p u) (j p u) A.σ A.q w*z^A.n p u := by
  unfold mix lower
  simp only [plain,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,ite_self,add_zero,
    core,Law.level,Law.parameter,logs,base,Grid.leftOver,c,j,src,n,log,Law.next]
  ring

lemma invalid (h : ¬A.L.legal p u) : A.incoming p u w z=0 := by
  cases u with
  | add _ => exact (h True.intro).elim
  | bend => simp [incoming,bend,(A.G.flat _ (not_not.mp h)).1]
  | lower =>
    by_cases ht : plain p
    · have he : logs p = 0 := Nat.eq_zero_of_not_pos (fun hh => h ⟨ht,hh⟩)
      simp [incoming,lower,he]
    simp [incoming,lower,ht]

end Site
end Hilbert16.Transfer.Sector.Annulus
