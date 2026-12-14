module

public import Hilbert16.Flags.HoloJets
public import Hilbert16.CauchyGreen.Mixed

@[expose] public section

/-! Real derivatives along straight lines of a smooth background. -/

noncomputable section
open Filter Asymptotics Function Set Complex Topology
namespace Hilbert16.Flags

theorem norm_deriv_along_line {f : ℂ → ℂ} {s : ℝ → ℂ} {e : ℂ} {v : ℝ}
    (hs : ∀ t, HasDerivAt s e t) (k : ℕ) (hf : ContDiffAt ℝ k f (s v)) :
    ‖iteratedDeriv k (f ∘ s) v‖ ≤ ‖e‖^k * ‖iteratedFDeriv ℝ k f (s v)‖ := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    have hz : ContDiffAt ℝ (k+1) f (s v) := by simpa only [Nat.cast_succ] using hf
    let g := fun z => fderiv ℝ f z e
    have hg : ContDiffAt ℝ k g (s v) := (hz.fderiv_right le_rfl).clm_apply contDiffAt_const
    have hv : deriv (f ∘ s) =ᶠ[𝓝 v] g ∘ s := by
      have hu : ContDiffAt ℝ 1 f (s v) := hz.of_le (by simp)
      filter_upwards [(hs v).continuousAt.eventually (hu.eventually (by simp))] with t ht
      exact ((ht.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t (hs t)).deriv
    have hu := norm_iteratedFDeriv_clm_apply_const (c := e) (n := k) (hz.fderiv_right le_rfl) le_rfl
    rw [norm_iteratedFDeriv_fderiv] at hu
    rw [iteratedDeriv_succ',hv.iteratedDeriv_eq,pow_succ,mul_assoc]
    exact (ih hg).trans (mul_le_mul_of_nonneg_left hu (by positivity))

namespace Layout.Ray.Slice
variable {α β γ : Type*} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {g : Filter β} {q : Filter γ} {R : L.Ray g} {w : β → ℝ} {m : ℕ} {i : Fin (n+1)}
  {Y : ℝ} (S : R.Slice w q)

theorem real_test
    (hh : ∀ᶠ a in q, ContDiffAt ℝ m (R.test (S.idx a) i) (S.atPt a) ∧
      ∀ k ≤ m, ‖iteratedFDeriv ℝ k (R.test (S.idx a) i) (S.atPt a)‖ ≤ Y) :
    Jet m q S.time (S.test i) 1 1 := by
  simp only [← S.line_time] at hh
  refine ⟨hh.mono fun a h => h.1.comp _ (S.line_analytic a _).contDiffAt,fun k hk => ?_⟩
  refine IsBigO.of_bound (‖S.direction‖^k * Y) ?_
  filter_upwards [hh] with a h
  change ‖iteratedDeriv k (R.test (S.idx a) i ∘ S.line a) (S.time a)‖ ≤ _
  simp only [cost, Pi.one_apply,one_pow,mul_one,norm_one]
  exact (norm_deriv_along_line (S.line_deriv a) k (h.1.of_le (by exact_mod_cast hk))).trans
    (mul_le_mul_of_nonneg_left (h.2 k hk) (by positivity))

end Layout.Ray.Slice
end Hilbert16.Flags
