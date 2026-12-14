module

public import Hilbert16.Transfer.Generated.Band

@[expose] public section

/-! A coefficient tree stores functions on the ambient flag
and ordinary coordinates. Every branch ends at an ordinary
function. The same tree may be evaluated on many tests. -/

noncomputable section
namespace Hilbert16.Transfer

open Filter Set Topology Flags
variable {n q : ℕ} {Y : Type}

abbrev Point (n : ℕ) (Y : Type) := (Fin (n+1) → ℂ) × Y

@[ext] structure Support where
  set : Set ℝ
  finite : LeftFinite set

namespace Support
def cut (s : Support) (d : ℝ) := (s.finite d).toFinset

@[simp] lemma mem_cut {s : Support} {d t : ℝ} : t ∈ s.cut d ↔ t ∈ s.set ∧ t ≤ d :=
  Set.Finite.mem_toFinset _

instance : Zero Support := ⟨⟨∅,LeftFinite.of_finite finite_empty⟩⟩

@[simp] lemma zero_set : (0:Support).set = ∅ := rfl
@[simp] lemma zero_cut (d) : (0:Support).cut d = ∅ := by ext; simp

def union (s t : Support) : Support := ⟨s.set ∪ t.set,s.finite.union t.finite⟩

@[simp] lemma union_zero : union 0 0 = 0 := by
  ext t; simp [union]

end Support

inductive Tree (n : ℕ) (Y : Type) : ℕ → Type
  | pair (F : Bool → Y → ℂ) : Tree n Y 0
  | step {q : ℕ} (F : Point n Y → ℂ) (I : Support) (H : ℝ → Tree n Y q) : Tree n Y (q+1)

namespace Tree

abbrev tip (F : Y → ℂ) : Tree n Y 0 := .pair fun _ => F

def sign (x : Point n Y) : Bool := decide (0 ≤ (x.1 0).im)

def root : Tree n Y q → Point n Y → ℂ
  | .pair F => fun x => F (sign x) x.2
  | .step F _ _ => F

def rows {q : ℕ} : Tree n Y q → List ℝ → Point n Y → ℂ
  | T, [] => T.root
  | .pair _, _::_ => 0
  | .step _ _ H, s::w => rows (H s) w

def sideArray (σ : Bool) {q : ℕ} : Tree n Y q → List ℝ → Y → ℂ
  | .pair F, [] => F σ
  | .step _ _ H, s::w => sideArray σ (H s) w
  | _, _ => 0

abbrev array (T : Tree n Y q) := T.sideArray true

/-- The single zero marker used by test-path budgets. No
analyticity of this marker is needed. -/
def marked (T : Tree n Y q) (w : List ℝ) (y : Y) :=
  if T.array w y = 0 then T.sideArray false w y else T.array w y

lemma marked_eq_zero {T : Tree n Y q} {w y} :
    T.marked w y = 0 ↔ ∀ σ,T.sideArray σ w y = 0 := by
  unfold marked array
  split <;> simp_all

def zero : (q : ℕ) → Tree n Y q
  | 0 => .tip 0
  | q+1 => .step 0 0 (fun _ => zero q)

instance : Zero (Tree n Y q) := ⟨zero q⟩

lemma zero_tip : (0 : Tree n Y 0) = .tip 0 := rfl
lemma zero_step : (0 : Tree n Y (q+1)) = .step 0 0 (fun _ => 0) := rfl

@[simp] lemma zero_root : (0 : Tree n Y q).root = 0 := by cases q <;> rfl

@[simp] lemma zero_sideArray (σ) (w : List ℝ) : (0 : Tree n Y q).sideArray σ w = 0 := by
  induction q generalizing w with
  | zero => cases w <;> rfl
  | succ q ih => cases w with
    | nil => rfl
    | cons t w => exact ih w

@[simp] lemma zero_array (w : List ℝ) : (0 : Tree n Y q).array w = 0 := zero_sideArray true w

def Null (T : Tree n Y q) (O : Set Y) := ∀ w y, y ∈ O → ∀ σ,T.sideArray σ w y = 0

lemma null_zero (O : Set Y) : (0 : Tree n Y q).Null O := by simp [Null]

def bands (T : Tree n Y q) (O : Set Y) (v : ℂ → Point n Y) : Layout.TestPath.Bands (O → ℂ) where
  band w z := T.rows w (v z)
  array w y := T.marked w y

lemma null_bands {T : Tree n Y q} {O : Set Y} (h : T.Null O) (v) : ∀ w, (T.bands O v).array w = 0 :=
  fun w => funext fun y => marked_eq_zero.mpr (h w y y.2)

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y]

def Legal {q : ℕ} (O : Set Y) : Tree n Y q → Prop
  | .pair F => ∀ σ,AnalyticOnNhd ℂ (F σ) O
  | .step _ I H => (∀ s ∉ I.set, H s = 0) ∧ ∀ s, Legal O (H s)

lemma legal_zero (O : Set Y) : Legal O (0 : Tree n Y q) := by
  induction q with
  | zero => exact fun _ _ _ => analyticAt_const
  | succ q ih => exact ⟨fun _ _ => rfl,fun _ => ih⟩

end Tree

end Hilbert16.Transfer
