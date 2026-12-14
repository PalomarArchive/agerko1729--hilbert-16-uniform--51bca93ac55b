module

public import Hilbert16.Flags.NearIdentity
public import Hilbert16.Flags.RawConvolution

@[expose] public section

/-! Restrict holomorphic coefficients to the real ordinary slice. -/

noncomputable section
open Function Filter Set Topology
open scoped Classical
namespace Hilbert16.Transfer
open Flags Exponent
variable {n q : ℕ} {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
  {ξ : X → Y} {J : Set X} {b : X}

theorem Read.analytic_slice (hs : AnalyticOnNhd ℝ ξ J) {f : Y → ℂ} (hf : AnalyticOnNhd ℂ f (ξ '' J)) :
    AnalyticOnNhd ℝ (f ∘ ξ) J :=
  fun _ hx => ((hf _ (mem_image_of_mem _ hx)).restrictScalars (𝕜 := ℝ)).comp (hs _ hx)

def Read.slice (h : AnalyticOnNhd ℝ ξ J) (hb : b ∈ J) :
    Read (ξ '' J) (AnalyticGerm ℝ ℂ b) where
  map f := if ha : AnalyticAt ℝ (f ∘ ξ) b then AnalyticGerm.of (f ∘ ξ) ha else 0
  zero := by rw [dite_eq_left (show AnalyticAt ℝ ((0 : Y → ℂ) ∘ ξ) b from analyticAt_const)]; rfl
  add hf hg := by
    rw [dite_eq_left (Read.analytic_slice h hf b hb),dite_eq_left (Read.analytic_slice h hg b hb),
      dite_eq_left (Read.analytic_slice h (hf.add hg) b hb)]
    rfl
  mul hf hg := by
    rename_i f g
    have hm : AnalyticOnNhd ℂ (f*g) (ξ '' J) := hf.mul hg
    rw [dite_eq_left (Read.analytic_slice h hf b hb),dite_eq_left (Read.analytic_slice h hg b hb),
      dite_eq_left (Read.analytic_slice h hm b hb)]
    rfl

lemma Read.slice_eq (h : AnalyticOnNhd ℝ ξ J) (hb : b ∈ J) {f : Y → ℂ}
    (hf : AnalyticOnNhd ℂ f (ξ '' J)) :
    (Read.slice h hb).map f = AnalyticGerm.of (f ∘ ξ) (Read.analytic_slice h hf _ hb) :=
  dite_eq_left _

lemma Read.slice_eq_zero (h : AnalyticOnNhd ℝ ξ J) (ho : IsOpen J) (hc : IsPreconnected J)
    (hb : b ∈ J) {f : Y → ℂ} (hf : AnalyticOnNhd ℂ f (ξ '' J)) :
    (Read.slice h hb).map f = 0 ↔ EqOn f 0 (ξ '' J) := by
  rw [Read.slice_eq h hb hf,AnalyticGerm.of_eq_zero]
  constructor
  · rintro he _ ⟨x,hx,rfl⟩
    exact (Read.analytic_slice h hf).eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hb he hx
  exact fun he => (ho.eventually_mem hb).mono fun _ hx => he (mem_image_of_mem _ hx)

namespace Tree
variable {D : Tree n Y q} {O : Set Y} {v : Exponent q} {F : Y → ℂ} {d : ℕ}

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] in
lemma First.at_order (h : First O D v F d) : D.array v.toList = F := by
  induction h with
  | pair => rfl
  | step _ _ ih => rw [toList_cons]; exact ih

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] in
lemma First.agrees (h : First O D v F d) : EqOn (D.sideArray false v.toList) (D.array v.toList) O := by
  induction h with
  | pair _ he => exact he
  | step _ _ ih => rw [toList_cons]; exact ih

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] in
lemma First.before_both (σ : Bool) (h : First O D v F d) : ∀ t < v, EqOn (D.sideArray σ t.toList) 0 O := by
  induction h with
  | pair =>
    intro t ht
    exact (ht.ne (Subsingleton.elim _ _)).elim
  | step he _ ih =>
    intro t ht
    rw [toList_succ]
    rw [Exponent.lt_iff,head_cons,tail_cons] at ht
    rcases ht with ht|⟨ht,hv⟩
    · exact fun _ hy => he _ ht _ _ hy σ
    rw [ht]
    exact ih _ hv

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] in
lemma First.before (h : First O D v F d) : ∀ t < v, EqOn (D.array t.toList) 0 O :=
  h.before_both true

theorem formal_slice_zero (hd : D.Legal (ξ '' J)) (h : AnalyticOnNhd ℝ ξ J) (ho : IsOpen J)
    (hc : IsPreconnected J) (hb : b ∈ J)
    (he : ∀ v F d, Lead (ξ '' J) D v F d → (∀ σ,AnalyticOnNhd ℂ (F σ) (ξ '' J)) →
      EqOn (F false) (F true) (ξ '' J)) :
    D.formal (Read.slice h hb) = 0 ↔ D.Null (ξ '' J) := by
  rw [← Series.array_eq_zero_iff]
  constructor
  · intro hz
    by_contra hn
    obtain ⟨v,F,d,hf,ha,y,hy,hne⟩ := hd.first hn he
    have hh := hz v.toList
    rw [formal_array _ hd,hf.at_order,Read.slice_eq_zero h ho hc hb ha] at hh
    exact hne (hh hy)
  intro hn w
  rw [formal_array _ hd,Read.slice_eq_zero h ho hc hb (hd.analytic_array w)]
  exact fun _ hy => hn w _ hy true

end Tree
end Hilbert16.Transfer
