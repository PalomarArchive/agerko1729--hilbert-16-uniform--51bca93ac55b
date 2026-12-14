module

public import Hilbert16.Flags.ResponseTrial

@[expose] public section

/-! At a transition the real heights of the earlier scales
are negligible. Even the next cutoff weight, which uses the
modulus, dominates every multiple of the current real height. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Spectrum TrialSegment Implicit
variable {W V ι : Type}

open Layout Transfer Asymptotics
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  (L : Layout f l n) (b : Fin (n+1)) (x : β → Point n Y)

structure Overlap (m : Filter β) : Prop where
  large : ∀ j ≤ b, Tendsto (height j ∘ x) m atTop
  lower : ∀ j < b, (height j ∘ x) =o[m] (height b ∘ x)
  slow : ∀ j ≤ b, Rate m (height b ∘ x) 0 (coord j ∘ x)
  cost : ∀ j s, L.dep j → b ≤ j → L.child j < b → (∀ k ∈ s,k < b) →
    ∀ C, ∀ᶠ t in m, C*height b (x t) ≤ compensated j s (x t)

variable {L b x}
theorem Overlap.pull (h : Overlap L b x m) {γ : Type} {k : Filter γ} {e : γ → β} (he : Tendsto e k m) :
    Overlap L b (x ∘ e) k :=
  ⟨fun j hj => (h.large j hj).comp he,fun j hj => (h.lower j hj).comp_tendsto he,
   fun j hj _ ht => he.eventually (h.slow j hj _ ht),fun j s hd hj hl hs c => he.eventually (h.cost j s hd hj hl hs c)⟩

theorem Overlap.growth (h : Overlap L b x m) {i : Fin (n+1)} (hi : i < b) (C : ℝ) :
    Rate m (height b ∘ x) 0 (fun t => Real.exp (C*(1+height i (x t)))) := by
  have he := ((h.lower i hi).const_mul_left (2*|C|))
  intro d hd
  filter_upwards [he.bound (neg_pos.mpr hd),(h.large b le_rfl).eventually_ge_atTop 0,
    (h.large i hi.le).eventually_ge_atTop 1] with t ht hb hv
  rw [Real.norm_of_nonneg (Real.exp_nonneg _),Real.exp_le_exp]
  rw [Real.norm_of_nonneg hb] at ht
  have hl := (le_abs_self (2*|C| * height i (x t))).trans ht
  dsimp only [comp_apply] at *
  nlinarith only [hl,mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith : 0 ≤ 1+height i (x t)),
    mul_le_mul_of_nonneg_left hv (abs_nonneg C)]

theorem Overlap.damped (h : Overlap L b x m) {i : Fin (n+1)} (hi : i.val+1=b.val) {r : ℝ} (hr : 0 < r) (a : ℝ) :
    ∀ᶠ t in m,∀ v,L.JetDamped i (x t) r v → v ≤ Real.exp (-a * height b (x t)) := by
  have hh : ∀ᶠ t in m, ∀ j s,L.dep j → b ≤ j → L.child j < b → (∀ k ∈ s,k < b) →
      a/r*height b (x t) ≤ compensated j s (x t) := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun s => ?_
    by_cases hj : L.dep j ∧ b ≤ j ∧ L.child j < b ∧ (∀ k ∈ s,k < b)
    · exact (h.cost j s hj.1 hj.2.1 hj.2.2.1 hj.2.2.2 _).mono fun _ h _ _ _ _ => h
    exact .of_forall fun _ h₁ h₂ h₃ h₄ => (hj ⟨h₁,h₂,h₃,h₄⟩).elim
  filter_upwards [hh] with t ht v hv
  cases hv with
  | zero => exact Real.exp_nonneg _
  | cutoff j s hd hj hl hs hv =>
    have hg := ht j s hd (by omega) (by omega) (fun k hk => lt_of_le_of_lt (hs k hk) (by omega))
    rw [div_mul_eq_mul_div,div_le_iff₀ hr] at hg
    exact hv.trans (Real.exp_le_exp.mpr (by linarith))

theorem Overlap.lag {P : Probe (Point n Y)} (h : Overlap L b P.point P.l)
    {i : Fin (n+1)} (hi : i.val+1=b.val) (he : P.z = coord b ∘ P.point) : Lag L i P := by
  constructor
  · intro C; rw [he]; exact h.growth (by omega) C
  intro r hr a; rw [he]; exact h.damped hi hr a


end Hilbert16.Flags.Response
