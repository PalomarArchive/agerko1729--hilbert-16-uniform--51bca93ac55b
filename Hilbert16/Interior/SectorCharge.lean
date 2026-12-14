module

public import Hilbert16.Interior.SectorTerms

@[expose] public section

/-! # Splitting the exponential of a real clock at its leading scale -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace Canvas
variable (P : L.Canvas bg J) {i : Fin (n+1)} {c : Fin (n+1) → ℝ}
open Moving

def weighted (c : Fin (n+1) → ℝ) (x : Point n Y) := Complex.exp (-(∑ j,(c j:ℂ)*x.1 j))
def Shield (A : ℝ) (c : Fin (n+1) → ℝ) := ∀ i, Head c i → (∑ j ∈ Finset.Iio i, |c j|)/A < c i/2
def Ready (c : Fin (n+1) → ℝ) := ∀ {A}, P.SafeBook A → Shield A c

lemma shielded (c : Fin (n+1) → ℝ) : ∀ᶠ A in atTop, Shield A c := by
  refine eventually_all.mpr fun i => ?_
  by_cases h : Head c i
  · filter_upwards [eventually_gt_atTop 0,eventually_gt_atTop ((∑ j ∈ Finset.Iio i, |c j|)/(c i/2))]
      with A hA ht _
    rw [div_lt_iff₀ (half_pos h.1)] at ht
    rwa [div_lt_iff₀ hA,mul_comm]
  exact Eventually.of_forall fun _ ht => (h ht).elim

lemma Shield.buffers (h : Shield A c) : Buffers A c := fun _ he => (h _ he).trans (half_lt_self he.1)

variable {β : Type} {m : Filter β} {T : L.Moving m A B U p} {ord : β × ℂ → Y} {P}
    (hc : Head c i)

include hc
abbrev charges := Index.actions (show (0:ℝ)<1 by norm_num) hc.1
lemma charge_rate (j : ℕ) : (charges hc).rate j = j * c i := by
  change (j:ℝ)*1*c i = _; ring

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
lemma power_weight (j : ℕ) (x : β × ℂ) :
    T.eval ord (weighted c) x ^ j =
      Expansion.weight (T.Z i) (- (charges hc).rate j) x * T.eval ord (liftWeight i ((j:ℝ) • c)) x := by
  rw [charge_rate]
  change Complex.exp (-(T.layer c Finset.univ x))^j =
    Complex.exp (↑(-((j:ℝ)*c i)) * T.Z i x) * Complex.exp (-(T.layer ((j:ℝ) • c) (Finset.Iio i) x))
  rw [← Complex.exp_add,← Complex.exp_nat_mul,T.layer_split c hc.2]
  simp only [Moving.layer,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_neg,
    mul_assoc,← Finset.mul_sum]
  congr 1
  ring

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
lemma Ready.bound (h : P.Ready c) (hA : P.SafeBook A) :
    ∀ᶠ x in T.points 0 (T.zone i), ‖T.eval ord (weighted c) x‖ ≤ Real.exp (-(c i/2)*T.re i x) := by
  have hv : ∀ᶠ x in T.points 0 (T.zone i), ‖(0:ℂ)‖ ≤ 0 := .of_forall fun _ => by simp
  have ht := T.action_lower c (i:=i) (ρ:=c i) (d:=c i/2) (P.positive hA) (by linarith [h hA _ hc]) hv
  filter_upwards [ht] with x hx
  change ‖Complex.exp (-T.layer c Finset.univ x)‖ ≤ _
  rw [Complex.norm_exp,Complex.neg_re,Real.exp_le_exp,T.layer_split c hc.2]
  change c i/2*T.re i x ≤ ((c i:ℂ)*T.Z i x + (T.layer c (Finset.Iio i) x+0)).re at hx
  rw [add_zero] at hx
  linarith

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
lemma Ready.small (h : P.Ready c) (hA : P.SafeBook A) :
    Tendsto (T.eval ord (weighted c)) (T.points 0 (T.zone i)) (𝓝 0) :=
  squeeze_zero_norm' (Ready.bound hc h hA)
    (Real.tendsto_exp_atBot.comp ((T.re_large i 0).const_mul_atTop_of_neg (neg_lt_zero.mpr (half_pos hc.1))))

end Canvas
end Hilbert16.Flags.Layout
