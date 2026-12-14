module

public import Hilbert16.Transfer.One.Certified

@[expose] public section

/-! Finite algebra of shifted analytic functions in a single
set of positive monomials. Shifts do not affect the band buffer. -/

noncomputable section
namespace Hilbert16.Transfer
open Flags Flags.Layout Generated Set Filter Topology
variable {n : ℕ} {Y I : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [Fintype I] {J : Set Y} {V : Set (Point n Y)} {i : Fin (n+1)}

structure Catalogue (i : Fin (n+1)) (I : Type) where
  step : I → Exponent (i.val+1)
  pos : ∀ u, 0 < step u

namespace Catalogue
variable (C : Catalogue i I)

def gen {P : Type} (s : P → Exponent (i.val+1)) : Generators (i.val+1) P I :=
  ⟨s,C.step,C.pos⟩

def word (i : Fin (n+1)) (v : Exponent (i.val+1)) (x : Point n Y) :=
  character (fun j (w : Point n Y) => w.1 (down i.isLt j)) (.ofAdd v) x

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
@[simp] lemma word_zero (x : Point n Y) : word i 0 x = 1 := by simp [word]

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
lemma word_add (v w : Exponent (i.val+1)) (x : Point n Y) :
    word i (v+w) x = word i v x * word i w x := by
  simp [word]

def args (x : Point n Y) : Space Y I ℂ := (x.2,fun u => word i (C.step u) x)
def Plain (J : Set Y) (V : Set (Point n Y)) (F : Point n Y → ℂ) (a : Y → ℂ) :=
  ∃ H : Space Y I ℂ → ℂ, (∀ y ∈ J, AnalyticAt ℂ H (y,0)) ∧
    (∀ y, H (y,0)=a y) ∧ ∀ x ∈ V, F x = H (C.args x)

def Reads (J : Set Y) (V : Set (Point n Y)) (F : Point n Y → ℂ) :=
  ∃ (P : Type) (_ : Fintype P) (s : P → Exponent (i.val+1)) (H : P → Space Y I ℂ → ℂ),
    (∀ y ∈ J, ∀ u, AnalyticAt ℂ (H u) (y,0)) ∧
    ∀ x ∈ V, F x = ∑ u, word i (s u) x * H u (C.args x)

variable {C} {F G : Point n Y → ℂ} {a b : Y → ℂ}

namespace Reads

lemma congr (h : C.Reads J V F) (he : ∀ x ∈ V, F x = G x) : C.Reads J V G := by
  obtain ⟨P,_,s,H,ha,hf⟩ := h
  exact ⟨P,_,s,H,ha,fun x hx => (he _ hx).symm.trans (hf _ hx)⟩

lemma single (v : Exponent (i.val+1)) {H : Space Y I ℂ → ℂ} (ha : ∀ y ∈ J, AnalyticAt ℂ H (y,0))
    (he : ∀ x ∈ V, F x = word i v x * H (C.args x)) : C.Reads J V F :=
  ⟨Unit,inferInstance,fun _ => v,fun _ => H,fun _ hy _ => ha _ hy,by simpa using he⟩

lemma plain (h : C.Plain J V F a) : C.Reads J V F := by
  obtain ⟨H,ha,_,he⟩ := h
  exact single 0 ha (by simpa using he)

lemma const (t : ℂ) : C.Reads J V (fun _ => t) :=
  single (H := fun _ => t) 0 (fun _ _ => analyticAt_const) (by simp)

lemma add (h : C.Reads J V F) (h' : C.Reads J V G) : C.Reads J V (fun x => F x + G x) := by
  obtain ⟨P,_,s,H,ha,hf⟩ := h
  obtain ⟨Q,_,t,K,hb,hg⟩ := h'
  refine ⟨P ⊕ Q,inferInstance,Sum.elim s t,Sum.elim H K,?_,?_⟩
  · rintro y hy (u|u)
    · exact ha y hy u
    exact hb y hy u
  intro x hx
  dsimp only
  rw [Fintype.sum_sum_type,hf _ hx,hg _ hx]
  rfl

lemma mul (h : C.Reads J V F) (h' : C.Reads J V G) : C.Reads J V (fun x => F x * G x) := by
  obtain ⟨P,_,s,H,ha,hf⟩ := h
  obtain ⟨Q,_,t,K,hb,hg⟩ := h'
  refine ⟨P × Q,inferInstance,fun u => s u.1+t u.2,fun u z => H u.1 z * K u.2 z,
    fun y hy u => (ha _ hy _).mul (hb _ hy _),?_⟩
  intro x hx
  dsimp only
  rw [Fintype.sum_prod_type,hf _ hx,hg _ hx,Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  dsimp only
  rw [word_add]
  ring

lemma pow (h : C.Reads J V F) (q : ℕ) : C.Reads J V (fun x => F x ^ q) := by
  induction q with
  | zero => simpa using const (C := C) (J := J) (V := V) 1
  | succ q ih => simpa only [pow_succ] using ih.mul h

lemma sum {κ : Type*} {s : Finset κ} {D : κ → Point n Y → ℂ}
    (h : ∀ k ∈ s, C.Reads J V (D k)) : C.Reads J V (fun x => ∑ k ∈ s, D k x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using const (C := C) (J := J) (V := V) 0
  | @insert u s hu ih =>
    simp only [Finset.sum_insert hu]
    exact (h u (by simp)).add (ih fun k hk => h _ (by simp [hk]))

end Reads
end Catalogue
end Hilbert16.Transfer

