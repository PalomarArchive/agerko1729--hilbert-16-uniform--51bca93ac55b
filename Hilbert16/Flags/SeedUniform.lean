module

public import Hilbert16.Flags.ProfileOrigin

@[expose] public section

/-! One spare order of contact makes the Taylor remainder
bound independent of the family. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "X" => Point n (ι → ℂ)
local notation "Ω" => Point n (ι → ℂ) → ℂ
open scoped Classical
namespace Profile
variable {P : Profile n ι} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
    {q : ℕ} {u : Point n (ι→ℂ)} {b : ι→ℂ} {s : Point n (ι→ℂ) → (ι→ℂ)}

open Deck TargetFamily
variable {T : L.TargetFamily m B («Y»:=ι→ℂ)} {φ : β → ℂ → ι→ℂ} {d k : ℕ}
local notation "𝒞" => (fun x => request d (φ x) (T.place x) (T.ord x))


theorem predict_increment (g : ℂ → Y) (z : ℂ) (d : ℕ) (ha : AnalyticAt ℂ g z.re)
    (ht : ‖iteratedDeriv (d+3) g (z.re:ℂ)‖ ≤ 1) :
    ‖predict (d+1) g z-predict d g z‖ ≤ |z.im|^(d+3) := by
  refine (pi_norm_le_iff_of_nonneg (pow_nonneg (abs_nonneg _) _)).mpr fun j => ?_
  have h₁ := (norm_le_pi_norm (iteratedDeriv (d+3) g (z.re:ℂ)) j).trans ht
  have he : (predict (d+1) g z - predict d g z) j =
      Vertical.term (traceAxis g j) (Complex.I^(d+3)) (d+3) (d+3) z := by
    change Vertical.field _ (d+3) z - Vertical.field _ (d+2) z = _
    rw [Vertical.field,Finset.sum_range_succ,Pi.add_apply,Vertical.field,add_sub_cancel_left]
  rw [he,Vertical.term,traceAxis.jet j ha,norm_smul,norm_mul,norm_pow,Complex.norm_I,one_pow,one_mul,
    TrialSegment.divided,norm_div,norm_pow,Real.norm_eq_abs,Real.norm_of_nonneg (by positivity)]
  have h₂ : (1:ℝ) ≤ (d+3).factorial := by exact_mod_cast Nat.factorial_pos (d+3)
  exact (mul_le_mul (div_le_self (by positivity) h₂) h₁ (norm_nonneg _) (by positivity)).trans_eq (mul_one _)

theorem seed_uniform {z : β → ℂ} {b : β → ι→ℂ} (h : Seeded m y (d+1) φ z b) :
    ∀ᶠ x in m,‖b x-predict d (φ x) (z x)‖ ≤ 2*|(z x).im|^(d+3) := by
  obtain ⟨C,hC⟩ := h.accurate
  have ht := (h.jets (d+3) (by omega) (by omega)).norm.eventually_le_const (by simp : ‖(0:Y)‖ < 1)
  have hh : Tendsto (fun x => C*|(z x).im|) m (𝓝 0) := by simpa using h.height.abs.const_mul C
  filter_upwards [h.regular,ht,hC,hh.eventually_le_const zero_lt_one] with x ha ht hC hh
  have hp := predict_increment (φ x) (z x) d ha.1 ht
  have hq := dist_triangle (b x) (predict (d+1) (φ x) (z x)) (predict d (φ x) (z x))
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm] at hq
  rw [show d+1+3=(d+3)+1 by omega,pow_succ',← mul_assoc] at hC
  have he := mul_le_mul_of_nonneg_right hh (pow_nonneg (abs_nonneg (z x).im) (d+3))
  linarith only [hp,hq,hC,he]

end Profile
end Hilbert16.Flags.Layout
