module

public import Hilbert16.Interior.JetMass

@[expose] public section

/-!
# Three ratio regimes in the scalar induction (§12.14)

The selected order is m + 2. After dividing by the inner
scale, the exceptional linear term has coefficient η.
-/

noncomputable section
open Set Metric
namespace Hilbert16.Interior.Scalar

variable {m : ℕ}

def state (a : Coeff m) (t : ℂ) := depressed (a,t)

def linear (η t : ℂ) := η*t

def reduced (a : Coeff m) (f : ℂ → ℂ) (η : ℂ) := state a + f - linear η

theorem analytic_state (a : Coeff m) (t : ℂ) : AnalyticAt ℂ (state a) t :=
  (analytic_depressed _).comp (analyticAt_const.prod analyticAt_id)

theorem analytic_linear (η t : ℂ) : AnalyticAt ℂ (linear η) t := analyticAt_const.mul analyticAt_id

theorem mass_linear (η z : ℂ) (m : ℕ) : mass (m+1) (linear η) z = ‖η‖*(‖z‖+1) := by
  change mass (m+1) (fun t => η*id t) z = _
  rw [mass_mul,mass_id]

variable {a : Coeff m} {z η : ℂ} {f : ℂ → ℂ}

theorem analytic_reduced (hf : AnalyticAt ℂ f z) : AnalyticAt ℂ (reduced a f η) z :=
  ((analytic_state _ _).add hf).sub (analytic_linear _ _)

theorem reduced_lower (hf : AnalyticAt ℂ f z) :
    mass (m+1) (state a) z ≤ mass (m+1) (reduced a f η) z + ‖η‖*(‖z‖+1) + mass (m+1) f z := by
  have hg := analytic_reduced (a := a) (η := η) hf
  have ha := mass_add (m := m+1) hg (analytic_linear η z)
  have hb := mass_sub (m := m+1) (hg.add (analytic_linear η z)) hf
  rw [show reduced a f η + linear η - f = state a by unfold reduced; abel] at hb
  rw [mass_linear] at ha
  linarith

theorem reduced_jet (hf : AnalyticAt ℂ f z) (j : ℕ) :
    iteratedDeriv j (reduced a f η) z = iteratedDeriv j (state a) z + iteratedDeriv j f z -
      η * iteratedDeriv j id z := by
  have hs := analytic_state a z
  unfold reduced
  rw [iteratedDeriv_sub (hs.add hf).contDiffAt (analytic_linear _ _).contDiffAt,
    iteratedDeriv_add hs.contDiffAt hf.contDiffAt]
  change _ + _ - iteratedDeriv j (fun t => η * id t) z = _
  rw [iteratedDeriv_const_mul_field]

theorem reduced_large (hf : AnalyticAt ℂ f z) :
    ‖η‖ ≤ ‖iteratedDeriv 1 (reduced a f η) z‖ + mass (m+2) (state a) z + mass (m+2) f z := by
  have he := reduced_jet (a := a) (η := η) hf 1
  simp only [iteratedDeriv_id,one_ne_zero,↓reduceIte,mul_one] at he
  let s := iteratedDeriv 1 (state a) z
  let t := iteratedDeriv 1 f z
  let g := iteratedDeriv 1 (reduced a f η) z
  have hh : η = s+t-g := by dsimp [s,t,g]; rw [he]; ring
  have hs := entry (f := state a) (z := z) (show 1 ≤ m+2 by omega)
  have ht := entry (f := f) (z := z) (show 1 ≤ m+2 by omega)
  calc
    ‖η‖ = ‖s+t-g‖ := congrArg norm hh
    _ ≤ ‖s‖+‖t‖+‖g‖ := (norm_sub_le ..).trans (by linarith [norm_add_le s t])
    _ ≤ _ := by dsimp [s,t,g]; linarith

theorem reduced_top (hf : AnalyticAt ℂ f z) :
    1 ≤ ‖iteratedDeriv (m+2) (reduced a f η) z‖ + mass (m+2) f z := by
  have he := reduced_jet (a := a) (η := η) hf (m+2)
  rw [iteratedDeriv_id,ite_eq_right (by omega),ite_eq_right (by omega),mul_zero,sub_zero,
    show iteratedDeriv (m+2) (state a) z = ((m+2).factorial:ℂ) from depressed_top a z] at he
  have hs : (1:ℝ) ≤ ((m+2).factorial:ℕ) := by exact_mod_cast Nat.factorial_pos (m+2)
  have hb := norm_sub_le (iteratedDeriv (m+2) (reduced a f η) z) (iteratedDeriv (m+2) f z)
  rw [show iteratedDeriv (m+2) (reduced a f η) z - iteratedDeriv (m+2) f z = _ from
    sub_eq_iff_eq_add.mpr he,Complex.norm_natCast] at hb
  linarith [entry (f := f) (z := z) (le_refl (m+2))]

theorem reduced_upper (hf : AnalyticAt ℂ f z) :
    mass (m+2) (reduced a f η) z ≤ mass (m+2) (state a) z + mass (m+2) f z + ‖η‖*(‖z‖+1) := by
  have h := analytic_state a z
  have hs := mass_add (m := m+2) h hf
  have hb := mass_sub (m := m+2) (h.add hf) (analytic_linear η z)
  rw [mass_linear] at hb
  unfold reduced
  linarith

end Hilbert16.Interior.Scalar
