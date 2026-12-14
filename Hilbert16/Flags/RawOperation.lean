module

public import Hilbert16.Flags.RowWords

@[expose] public section

/-!
# Applying an analytic operation to clean coefficient trees

The argument of each divided derivative is the family
of actual zero children. Products collect all increments
of the indicated word before the parent is read.
-/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Transfer.Tree
open Flags Generated
variable {n q : ℕ} {Y I : Type} [Fintype I] [DecidableEq I]

def centers (D : I → Tree n Y (q+1)) (i : I) := (D i).next 0
def feed (D : I → Tree n Y q) (x : Point n Y) (i : I) := (D i).root x

def tipFeed : {q : ℕ} → (I → Tree n Y q) → Y → I → ℂ
  | 0,D => fun y i => (D i).value y
  | _+1,D => tipFeed (centers D)

def operation : {q : ℕ} → (D : I → Tree n Y q) → (∀ i, (D i).Clean) →
    ((I → ℂ) → ℂ) → Tree n Y q
  | 0,D,_,F => .tip (F ∘ tipFeed D)
  | _+1,D,h,F =>
    let H := fun w => operation (centers D) (fun i => (h i).2) (divided F w)
    (local_terms D H h).collect (F ∘ feed D)

variable (D : I → Tree n Y q) (hd : ∀ i, (D i).Clean) (F : (I → ℂ) → ℂ)

omit [Fintype I] [DecidableEq I] in
theorem feed_tip (D : I → Tree n Y 0) (hd : ∀ i,(D i).Clean) (x : Point n Y) : feed D x = tipFeed D x.2 := by
  funext i
  unfold feed tipFeed
  have ht := hd i
  cases he : D i with
  | pair F =>
    rw [he] at ht
    change F (sign x) x.2 = F true x.2
    cases sign x
    · exact congrFun ht _
    rfl

@[simp] theorem operation_root : (operation D hd F).root = F ∘ feed D := by
  cases q with
  | zero => ext x; rw [comp_apply,feed_tip D hd]; rfl
  | succ q => rfl

@[simp] theorem divided_nil : divided F [] = F := by
  ext y
  have he (u : Fin 0 → Space (I → ℂ) I ℂ) :
      iteratedFDeriv ℂ 0 (translated F) (y,0) u / ((0:ℕ).factorial : ℂ) = F y := by
    rw [iteratedFDeriv_zero_apply]
    simp [translated]
  exact he _

theorem sum_singleton {M : Type*} (a : M) (H : M → Tree n Y q) : sum {a} H = H a := by
  induction q with
  | zero => simp only [sum,Finset.sum_singleton,pair_values]
  | succ q ih =>
    have hs : Support.unions {a} (fun j => (H j).support) = (H a).support := by ext; simp
    simp only [sum,Finset.sum_singleton,hs,ih]
    exact step_eta _

omit [DecidableEq I] in
theorem local_origin {D : I → Tree n Y (q+1)} (hd : ∀ i, (D i).Clean)
    (H : List I → Tree n Y q) : (local_terms D H hd).index 0 = {[]} := by
  obtain ⟨a,ha,h⟩ := exists_gap D hd
  ext w
  rw [Local.mem_index,Finset.mem_singleton]
  constructor
  · rintro ⟨t,ht,hu⟩
    have he := (mixed_bound D h _ w ht).trans hu
    by_contra hn
    exact (mul_pos (Nat.cast_pos.mpr (List.length_pos_of_ne_nil hn)) ha).not_ge he
  rintro rfl
  exact ⟨0,rfl,le_rfl⟩

theorem operation_center {D : I → Tree n Y (q+1)} (hd : ∀ i, (D i).Clean) (F : (I → ℂ) → ℂ) :
    (operation D hd F).next 0 = operation (centers D) (fun i => (hd i).2) F := by
  let H := fun w => operation (centers D) (fun i => (hd i).2) (divided F w)
  change sum ((local_terms D H hd).index 0) (fun w => (terms D H w).next 0) = _
  rw [local_origin hd,sum_singleton]
  simp only [terms,mixed,lift,next,ite_true,H,divided_nil]

theorem operation_clean : (operation D hd F).Clean := by
  induction q with
  | zero => rfl
  | succ q ih =>
    refine ⟨?_,?_⟩
    · obtain ⟨a,ha,h⟩ := exists_gap D hd
      intro t ht
      obtain ⟨w,hw⟩ := mem_iUnion.mp ht
      exact (mul_nonneg (Nat.cast_nonneg _) ha.le).trans (mixed_bound D h _ w hw)
    rw [operation_center]
    exact ih _ _

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J : Set Y} {U : Set (I → ℂ)}

omit [DecidableEq I] in
theorem analytic_tipFeed (hD : ∀ i, (D i).Legal J) : AnalyticOnNhd ℂ (tipFeed D) J := by
  induction q with
  | zero =>
    intro y hy
    refine AnalyticAt.pi fun i => ?_
    have h := hD i
    rw [← pair_values (D i)] at h
    exact h true y hy
  | succ q ih => exact ih _ (fun i => (hD i).unroll.2 0)

theorem legal_operation (hD : ∀ i, (D i).Legal J) (hU : MapsTo (tipFeed D) J U)
    (hF : AnalyticOnNhd ℂ F U) : (operation D hd F).Legal J := by
  induction q generalizing F with
  | zero => exact fun _ y hy => (hF _ (hU hy)).comp (analytic_tipFeed D hD y hy)
  | succ q ih =>
    apply Local.legal_collect
    intro w
    exact legal_mixed D hD (ih _ _ _ (fun i => (hD i).unroll.2 0) hU (analytic_divided hF w)) w

end Hilbert16.Transfer.Tree
