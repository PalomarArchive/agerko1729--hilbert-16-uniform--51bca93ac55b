module

public import Hilbert16.Flags.ComplexLimit

@[expose] public section

/-!
# Expanding one parent of an analytic flag combination

Only generators with positive first entry are expanded. The
others become ordinary arguments of the coefficient functions.
-/

noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace Hilbert16.Flags.Generated
open Exponent
variable {K α P I E : Type*} [RCLike K] {n : ℕ}

abbrev Character (n : ℕ) (α K : Type*) [Monoid K] :=
  Multiplicative (Exponent n) →* (α → K)

def remaining (χ : Character (n+1) α K) : Character n α K where
  toFun a := χ (.ofAdd (cons 0 a.toAdd))
  map_one' := by simp
  map_mul' a b := by
    change χ (.ofAdd (cons 0 (a.toAdd + b.toAdd))) = _
    rw [show cons 0 (a.toAdd + b.toAdd) = cons 0 a.toAdd + cons 0 b.toAdd from by
      simpa using cons_add 0 0 a.toAdd b.toAdd]
    exact map_mul χ _ _

theorem remaining_small {l : Filter α} {χ : Character (n+1) α K}
    (h : ∀ a, 0 < a → Tendsto (χ (.ofAdd a)) l (𝓝 0)) (b : Exponent n) (hb : 0 < b) :
    Tendsto (remaining χ (.ofAdd b)) l (𝓝 0) :=
  h _ (lt_iff.mpr (Or.inr ⟨rfl,by simpa⟩))

theorem split_character (χ : Character (n+1) α K) (a : Exponent (n+1)) :
    χ (.ofAdd a) = χ (.ofAdd (cons (head a) 0)) * remaining χ (.ofAdd (tail a)) := by
  have he : a = cons (head a) 0 + cons 0 (tail a) := by rw [← cons_add]; simp
  nth_rw 1 [he]
  exact map_mul χ _ _

@[simp] theorem remaining_character (Z : Fin (n+1) → α → ℂ) :
    remaining (character Z) = character (Fin.tail Z) := by
  apply MonoidHom.ext
  intro a
  funext t
  change Complex.exp (-charge Z (cons 0 a.toAdd) t) = Complex.exp (-charge (Fin.tail Z) a.toAdd t)
  unfold charge
  rw [Fin.sum_univ_succ]
  simp [cons,Fin.tail]

namespace Generators
variable (A : Generators (n+1) P I)

abbrev Active := {i | head (A.step i) ≠ 0}
abbrev Dormant := {i | head (A.step i) = 0}

def front : Generators (n+1) P A.Active := ⟨A.shift,fun i => A.step i,fun _ => A.pos _⟩

theorem active_pos (i : A.Active) : 0 < head (A.step i) :=
  ((lt_iff.mp (A.pos i)).resolve_right fun h => i.2 h.1.symm)

theorem dormant_pos (i : A.Dormant) : 0 < tail (A.step i) :=
  ((lt_iff.mp (A.pos i)).resolve_left fun h => (lt_irrefl _ (i.2 ▸ h))).2

def levels : Generators 1 P A.Active :=
  ⟨fun p => cons (head (A.shift p)) 0,fun i => cons (head (A.step i)) 0,
    fun i => lt_iff.mpr (.inl (A.active_pos i))⟩

def level (u : P × List A.Active) := head (A.front.index u)

theorem levels_index (u : P × List A.Active) : A.levels.index u = cons (A.level u) 0 := by
  have hh (w : List A.Active) : head (A.levels.advance w) = head (A.front.advance w) := by
    induction w with
    | nil => rfl
    | cons i w ih =>
      change head (A.levels.step i + A.levels.advance w) = head (A.front.step i + A.front.advance w)
      rw [head_add,head_add,ih]
      rfl
  apply Exponent.inj
  · simp only [level,index,head_cons,head_add,hh]
    rfl
  exact Subsingleton.elim _ _

variable [Fintype P] [Fintype I]

theorem parents : LeftFinite (range A.level) :=
  A.front.tree.1.mono (by rintro _ ⟨u,rfl⟩; exact ⟨_,mem_range_self u,rfl⟩)

def cut (r : ℝ) := (A.parents r).toFinset

@[simp] theorem mem_cut {r h : ℝ} : h ∈ A.cut r ↔ h ∈ range A.level ∧ h ≤ r :=
  Set.Finite.mem_toFinset _

def pieces (h : ℝ) := A.levels.terms (cons h 0)

@[simp] theorem mem_pieces {h : ℝ} {u : P × List A.Active} :
    u ∈ A.pieces h ↔ A.level u = h := by
  rw [pieces,mem_terms,levels_index]
  exact ⟨fun he => congrArg head he,fun he => by rw [he]⟩

def child (h : ℝ) : Generators n ↥(A.pieces h) A.Dormant :=
  ⟨fun u => tail (A.front.index u),fun i => tail (A.step i),fun i => A.dormant_pos i⟩

variable (χ : Character (n+1) α K)

def idle (t : α) (i : A.Dormant) := χ (.ofAdd (A.step i)) t

theorem child_inputs (h : ℝ) (t : α) : (A.child h).inputs (remaining χ) t = A.idle χ t := by
  ext i
  change χ (.ofAdd (cons 0 (tail (A.step i)))) t = _
  rw [show cons 0 (tail (A.step i)) = A.step i from inj (by exact i.2.symm) (by simp)]
  rfl

def flatten (x : Space (Space E A.Dormant K) A.Active K) : Space E I K :=
  (x.1.1,fun i => if h : head (A.step i) = 0 then x.1.2 ⟨i,h⟩ else x.2 ⟨i,h⟩)

omit [Fintype P] in
theorem analytic_flatten [NormedAddCommGroup E] [NormedSpace K E]
    (x : Space (Space E A.Dormant K) A.Active K) : AnalyticAt K A.flatten x := by
  apply AnalyticAt.prod (analyticAt_fst.comp analyticAt_fst)
  apply AnalyticAt.pi
  intro i
  by_cases h : head (A.step i) = 0
  · simp only [dite_eq_left h]
    exact ((ContinuousLinearMap.proj (R := K) (φ := fun _ : A.Dormant => K) ⟨i,h⟩).analyticAt _).comp
      (analyticAt_snd.comp analyticAt_fst)
  simp only [dite_eq_right h]
  exact ((ContinuousLinearMap.proj (R := K) (φ := fun _ : A.Active => K) ⟨i,h⟩).analyticAt _).comp
    analyticAt_snd

omit [Fintype P] [Fintype I] in
theorem flatten_inputs (y : E) (t : α) :
    A.flatten ((y,A.idle χ t),A.front.inputs χ t) = (y,A.inputs χ t) := by
  ext i
  · rfl
  simp only [flatten]
  split <;> rfl

end Generators
end Hilbert16.Flags.Generated
