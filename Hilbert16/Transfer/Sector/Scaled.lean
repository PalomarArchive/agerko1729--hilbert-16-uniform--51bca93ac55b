module

public import Hilbert16.Transfer.Sector.Alphabet

@[expose] public section

/-! A common state radius and ordinary parameter domain for
arbitrarily small Taylor budgets. -/

noncomputable section
namespace Hilbert16.Transfer.Sector.Alphabet
open Set Filter Topology Metric Cluster.Letters
open Flags.Generated (WordExpansion)
variable {P I : Type} [Fintype I] [NormedAddCommGroup P] [NormedSpace ℂ P]

variable {H : Set I} {p : P} {f : Field P I} (T : WordExpansion p f) {r A d : ℝ}

structure Scaled (H : Set I) (T : WordExpansion p f) (A d : ℝ) where
  r : ℝ
  pos : 0 < r
  small : r ≤ T.span
  b : ℝ
  room : 0 < b
  inner : b ≤ min d T.radius
  V : Word H → ℝ
  sums : Summable V
  nonneg : ∀ i,0 ≤ V i
  bound : ∑' i,V i ≤ 1/8
  fit : ∀ y ∈ ball (origin p) b, ∀ w, ‖terms T r y w‖*Real.exp (A*w.val.length) ≤ d*V w

omit [NormedSpace ℂ P] in
lemma carrier_ball (y : Carrier P I) : y ∈ ball (origin p) r ↔
    y.1 ∈ ball p r ∧ ‖y.2.1‖ < r ∧ ‖y.2.2‖ < r := by
  rw [mem_ball,Prod.dist_eq,max_lt_iff,Prod.dist_eq,max_lt_iff]
  simp only [origin,dist_zero_right,mem_ball]

theorem exists_scaled (hA : 0 ≤ A) (hd : 0 < d) :
    Nonempty (Scaled H T A d) := by
  have hs := T.span_pos
  have hp := T.radius_pos
  have ht (w : Word H) : 0 ≤ T.bound w.val :=
    (by positivity : 0 ≤ ‖T.coeff w.val p‖ * T.span^w.val.length).trans (T.majorant _ (mem_ball_self hp) _)
  let t := ∑' w : Word H, T.bound w.val
  have ht' : 0 ≤ t := tsum_nonneg ht
  let c := (1/8)/(1+t)
  have hc : 0 < c := by unfold c; positivity
  let r := T.span / Real.exp A
  have hr : 0 < r := div_pos hs (Real.exp_pos _)
  have he : r*Real.exp A = T.span := div_mul_cancel₀ _ (Real.exp_ne_zero _)
  let b := min (min d T.radius) (min r (d*c*r*r))
  have hb : 0 < b := by unfold b; positivity
  refine ⟨r,hr,div_le_self hs.le (Real.one_le_exp hA),b,hb,min_le_left _ _,fun w => c*T.bound w.val,
    (T.summable.comp_injective Subtype.val_injective).mul_left c,fun i => mul_nonneg hc.le (ht i),?_,?_⟩
  · rw [tsum_mul_left,← show t = ∑' w : Word H,T.bound w.val from rfl]
    unfold c
    rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith)]
    linarith
  intro y hy w
  obtain ⟨hy,ha,_⟩ := (carrier_ball y).mp hy
  have hu (i) : ‖y.2.1 i‖ ≤ min r (d*c*r*r) :=
    ((norm_le_pi_norm _ i).trans ha.le).trans (min_le_right _ _)
  have h₁ (i) : ‖cells y.2.1 r i‖*Real.exp A ≤ T.span := by
    rw [← he]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    cases i with
    | none => simp [cells,abs_of_pos hr]
    | some i => exact (hu i).trans (min_le_left _ _)
  have h₂ (i) : ‖cells y.2.1 r (some i)‖*Real.exp A ≤ d*c*r*T.span := by
    rw [← he,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((hu i).trans (min_le_right _ _)) (Real.exp_pos _).le
  have hf := active h₁ h₂ w
  have hm := T.majorant y.1 (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hy) w.val
  rw [terms,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,div_mul_eq_mul_div,
    div_le_iff₀ hr,mul_assoc]
  refine (mul_le_mul_of_nonneg_left hf (norm_nonneg _)).trans ?_
  convert mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ d*c*r) using 1 <;> ring

end Hilbert16.Transfer.Sector.Alphabet
