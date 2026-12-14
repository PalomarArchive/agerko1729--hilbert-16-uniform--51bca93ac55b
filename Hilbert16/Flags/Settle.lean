module

public import Hilbert16.Flags.TraversalCenter

@[expose] public section

/-! Use a single terminal germ on the central branch. When the
two sides agree only on the parameterized terminal set, this
keeps every value at which the centre will be read. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Transfer.Tree
open Expansion Flags Generated TrialSegment
variable {n q : ℕ} {X Y I : Type} {l : Filter X} {x y : X → Point n Y}
  {W f g : X → ℂ} {D E : Tree n Y (q+1)} {V : Tree n Y q} {J : Set Y}
local notation "U" => Complex.re ∘ W

def settle : {q : ℕ} → Tree n Y q → Tree n Y q
  | 0,P => .tip P.value
  | _+1,P => .step P.root P.support.upper
      (fun t => if t < 0 then 0 else if t = 0 then settle (P.next 0) else P.next t)

@[simp] theorem settle_root (D : Tree n Y (q+1)) : D.settle.root = D.root := rfl

@[simp] theorem settle_center (D : Tree n Y (q+1)) : D.settle.next 0 = (D.next 0).settle := by simp [settle,next]

lemma settle_off (D : Tree n Y (q+1)) {t : ℝ} (ht : t ≠ 0) : D.settle.next t = D.trim.next t := by
  simp [settle,trim,next,ht]

@[simp] theorem settle_zero : (0 : Tree n Y q).settle = 0 := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [settle,zero_step]
    congr 1
    · ext t; simp [support,Support.upper]
    funext t; simp [next,ih]

@[simp] theorem settle_centerValue (P : Tree n Y q) : P.settle.centerValue = P.centerValue := by
  induction q with
  | zero => rfl
  | succ q ih => rw [centerValue,settle_center,ih];rfl

theorem settle_clean (P : Tree n Y q) : P.settle.Clean := by
  induction q with
  | zero => rfl
  | succ q ih =>
    refine ⟨fun _ h => h.2,?_⟩
    rw [settle_center];exact ih _

theorem Cleared.evaluates (hc : V.Cleared J 0) {a : Point n Y} (ha : q = 0 → a.2 ∈ J) :
    V.settle.root a = V.root a := by
  cases q with
  | zero =>
    rcases V with ⟨g⟩
    change g true a.2 = g (sign a) a.2
    cases sign a
    · exact (hc.agrees (ha rfl)).symm
    rfl
  | succ q => rfl

theorem crossingError_settle (hc : D.Cleared J 0) (ha : q = 0 → ∀ᶠ u in l,(y u).2 ∈ J) (d : ℝ) :
    crossingError x y W D.settle d =ᶠ[l] crossingError x y W D.trim d := by
  have ht : ∀ᶠ u in l,q = 0 → (y u).2 ∈ J := by
    by_cases h : q = 0
    · exact (ha h).mono fun _ h _ => h
    exact .of_forall fun _ h' => (h h').elim
  filter_upwards [ht] with u hu
  have he (t) : (D.settle.next t).root (y u) = (D.trim.next t).root (y u) := by
    rcases eq_or_ne t 0 with rfl|ht
    · rw [settle_center,trim_center,trim_root]
      exact hc.next.evaluates hu
    rw [settle_off D ht]
  simp only [crossingError,Collars.errorAt,comp_apply,Pi.sub_apply,Finset.sum_apply,Pi.mul_apply,
    settle_root,trim_root,he]
  rfl

theorem Legal.settle [NormedAddCommGroup Y] [NormedSpace ℂ Y] (h : V.Legal J) : V.settle.Legal J := by
  induction q with
  | zero => cases V;exact fun _ => h true
  | succ q ih =>
    have ht := h.trim.unroll
    refine ⟨fun t hz => ?_,fun t => ?_⟩
    · change V.settle.next t = 0
      rcases eq_or_ne t 0 with rfl|hu
      · rw [settle_center,h.unroll.1 0 (fun he => hz ⟨he,by simp⟩),settle_zero]
      rw [settle_off V hu];exact ht.1 t hz
    change (V.settle.next t).Legal J
    rcases eq_or_ne t 0 with rfl|hu
    · rw [settle_center];exact ih (h.unroll.2 0)
    rw [settle_off V hu];exact ht.2 t

end Hilbert16.Transfer.Tree
