module

public import Hilbert16.Flags.DeckCharge
public import Hilbert16.Flags.DepthCost

@[expose] public section

/-! At the slowest scale the absence of a child makes the phase
independent of the ordinary input. -/

noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}

namespace Deck
variable {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {A p ε δ : ℝ} {d k : ℕ} {i : Fin (n+1)}
local notation "Ω" => late m B
local notation "P" => D.sample bg B

variable {M : ℝ} 
local notation "X" => D.sample bg B
local notation "R" => D.stage bg B
local notation "V" => D.shift bg
local notation "b" => (fun ε t => background bg (V ε t))
local notation "b₀" => (background bg D.seed)

variable (D bg B) (u v : β→ℂ→ι→ℂ)
local notation "S" => D.scene bg B
omit [Fintype ι] in
lemma zero_point (x : β × ℂ) : ((S u).point x).1 0 = ((S v).point x).1 0 :=
  congrArg Complex.exp (L.free_path_independent _ _ _ _ L.zero_free)

omit [Fintype ι] in
lemma zero_log (x : β × ℂ) (hj : L.dep i) (hi : L.child i ≤ 0) :
    (S u).path i x-(S v).path i x = bg i ((S u).ord x)-bg i ((S v).ord x) := by
  have he (t) : (L.coeff i t:ℂ)*((S u).point x).1 t = (L.coeff i t:ℂ)*((S v).point x).1 t := by
    by_cases h : L.coeff i t = 0
    · simp [h]
    rw [le_antisymm ((L.coeff_le_child h).trans hi) (Fin.zero_le _),D.zero_point B bg u v]
  unfold TargetFamily.path
  rw [L.path_rule ((S u).anchor x) ((S u).background x) i,L.path_rule ((S v).anchor x) ((S v).background x) i]
  simp only [rule,hj,ite_true]
  have hh : (∑ t,(L.coeff i t:ℂ)*((S u).point x).1 t) = (∑ t,(L.coeff i t:ℂ)*((S v).point x).1 t) :=
    Finset.sum_congr rfl fun t _ => he t
  simp only [TargetFamily.point] at hh
  rw [hh,add_sub_add_left_eq_sub]
  rfl

variable {D bg B u v} {s : Filter (β × ℂ)}
lemma zero_cover (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
    (hu : Tendsto (S u).ord s (𝓝 (lift y))) (hv : Tendsto (S v).ord s (𝓝 (lift y)))
    (hz : ∀ᶠ x in s,0 ≤ height 0 ((S u).point x)) :
    ∀ᶠ x in s,L.WeightCover 0 ((S u).point x) ((S v).point x) := by
  have ht (j) : ∀ᶠ x in s,L.dep j → L.child j ≤ 0 → ‖((S v).point x).1 j‖ ≤ 8*‖((S u).point x).1 j‖ := by
    by_cases hj : L.dep j ∧ L.child j ≤ 0
    swap
    · exact .of_forall fun _ h h' => (hj ⟨h,h'⟩).elim
    have ha := (hg j hj.1).continuousAt.tendsto
    have hb := ((ha.comp hv).sub (ha.comp hu)).norm
    rw [sub_self,norm_zero] at hb
    filter_upwards [hb.eventually_le_const (Real.log_pos (by norm_num : (1:ℝ) < 2))] with x hx _ _
    have hh : ‖(S v).path j x-(S u).path j x‖ ≤ Real.log 2 := by
      rw [D.zero_log B bg v u x hj.1 hj.2];exact hx
    exact (TargetFamily.double_exp_norm hh).trans (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))
  filter_upwards [eventually_all.mpr ht,hz] with x hx hz j t hj hi ht
  cases t with
  | none => simpa [compensated] using hx j hj hi
  | some w =>
    have he := le_antisymm (ht w (by simp)) (Fin.zero_le _)
    subst w
    rw [compensated,compensated,Option.elim_some,Option.elim_some,D.zero_point B bg v u,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hx j hj hi) (div_nonneg hz (norm_nonneg _))

end Deck
end Hilbert16.Flags.Layout


