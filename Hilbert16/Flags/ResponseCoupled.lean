module

public import Hilbert16.Flags.ResponseNearby

@[expose] public section

/-! A larger dependent cutoff may change by an unbounded
amount. Its modulus only needs a multiplicative comparison. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Spectrum TrialSegment Implicit
variable {W V ι : Type}

open Layout Transfer Asymptotics
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  (L : Layout f l n) (b : Fin (n+1)) (x : β → Point n Y)

def Coupled (m : Filter β) (y : β → Point n Y) :=
  ∀ j, L.dep j → b ≤ j → L.child j < b → ∃ D > 0, ∀ᶠ t in m,‖coord j (x t)‖ ≤ D * ‖coord j (y t)‖

variable {L b x} (h : Overlap L b x m) {y : β → Point n Y}
    (he : Nearby (b := b) (x := x) (m := m) y) (hc : Coupled L b x m y)
include h he hc

theorem Overlap.near_cost (j : Fin (n+1)) (s : Option (Fin (n+1))) (hd : L.dep j) (hj : b ≤ j)
    (hl : L.child j < b) (hs : ∀ k ∈ s,k < b) (C : ℝ) :
    ∀ᶠ t in m,C*height b (x t) ≤ compensated j s (y t) := by
  obtain ⟨D,hD,ht⟩ := hc j hd hj hl
  have hv : ∀ᶠ t in m,compensated j s (x t) ≤ (4*D)*compensated j s (y t) := by
    cases s with
    | none =>
      filter_upwards [ht] with t ht
      change ‖coord j (x t)‖ * 1 ≤ 4*D * (‖coord j (y t)‖ * 1)
      rw [mul_one,mul_one]; exact ht.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    | some k =>
      filter_upwards [ht,h.near_angle he (hs k rfl)] with t ht hq
      have hz := mul_le_mul ht hq.2 hq.1 (mul_nonneg hD.le (norm_nonneg _))
      refine hz.trans_eq ?_
      unfold compensated coord height
      simp only [Option.elim_some]
      ring
  filter_upwards [hv,h.cost j s hd hj hl hs (4*D*C)] with t hv ht
  exact le_of_mul_le_mul_left (by rw [← mul_assoc];exact ht.trans hv) (show 0 < 4*D by positivity)

omit h he hc in
theorem Overlap.near_lag {P : Probe (Point n Y)} (z : P.I → Point n Y) (h : Overlap L b z P.l)
    (he : Nearby (b := b) (x := z) (m := P.l) P.point) (hc : Coupled L b z P.l P.point)
    {i : Fin (n+1)} (hi : i.val+1=b.val) (hz : P.z = coord b ∘ z) : Lag L i P := by
  constructor
  · intro C; rw [hz]; exact h.near_growth he (by omega) C
  intro r hr a
  have hh : ∀ᶠ t in P.l, ∀ j s,L.dep j → b ≤ j → L.child j < b → (∀ k ∈ s,k < b) →
      a/r*height b (z t) ≤ compensated j s (P.point t) := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun s => ?_
    by_cases hj : L.dep j ∧ b ≤ j ∧ L.child j < b ∧ (∀ k ∈ s,k < b)
    · exact (h.near_cost he hc j s hj.1 hj.2.1 hj.2.2.1 hj.2.2.2 _).mono fun _ h _ _ _ _ => h
    exact .of_forall fun _ h₁ h₂ h₃ h₄ => (hj ⟨h₁,h₂,h₃,h₄⟩).elim
  rw [hz]
  filter_upwards [hh] with t ht v hv
  cases hv with
  | zero => exact Real.exp_nonneg _
  | cutoff j s hd hj hl hs hv =>
    have hg := ht j s hd (by omega) (by omega) (fun k hk => lt_of_le_of_lt (hs k hk) (by omega))
    rw [div_mul_eq_mul_div,div_le_iff₀ hr] at hg
    exact hv.trans (Real.exp_le_exp.mpr (by change -r*_ ≤ -a*height b (z t); linarith))


end Hilbert16.Flags.Response
