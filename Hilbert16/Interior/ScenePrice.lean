module

public import Hilbert16.Interior.SceneProfiles

@[expose] public section

/-! # A positive scalar amplitude with a bounded phase -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Base

variable {α ι : Type} [Fintype ι] {U : Generic α} {C : Clock U} {f : ι → ScalarAt α}

namespace Scheme
variable (S : Scheme C f) (i : ι)

def numerator (p : α) := (S.output i).coefficient p (C.center p)
def amount (p : α) := ‖S.numerator i p‖
def phase (p : α) := S.numerator i p / S.amount i p

theorem amount_pos (ha : ∀ᶠ z in U.base, f i z ≠ 0) :
    ∀ᶠ z in U.base, 0 < S.amount i z.1 := by
  filter_upwards [ha,S.formula] with z h he
  refine norm_pos_iff.mpr fun hn => h ?_
  rw [he i,Clock.value,Term.eval,show (S.output i).coefficient _ _ = 0 from hn,zero_mul,zero_mul]

theorem phase_limit (ha : ∀ᶠ z in U.base, f i z ≠ 0) :
    ∃ v, v ≠ 0 ∧ Tendsto (fun z : Line α => S.phase i z.1) U.line (𝓝 v) := by
  have hn : Tendsto (fun z : Line α => ‖S.phase i z.1‖) U.line (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(S.amount_pos i ha).filter_mono U.line_le] with x h
    rw [phase,norm_div,Complex.norm_real,Real.norm_of_nonneg h.le]
    exact (div_self h.ne').symm
  obtain ⟨v,hv,ht⟩ := norm_limit hn
  exact ⟨v,norm_ne_zero_iff.mp (by rw [hv]; exact one_ne_zero),ht⟩

theorem gain_formula (ha : ∀ᶠ z in U.base, f i z ≠ 0) :
    ∀ᶠ x in U.tested, (C.offset (project x):ℂ) * f i (project x) =
      (↑(S.amount i x.1 * Real.exp ((((S.output i).weight:ℝ)+1)*C.log x)):ℂ) *
      (sign C.direction * S.phase i x.1 * S.shape (S.args (project x)) i) := by
  filter_upwards [U.from_base.eventually (S.amount_pos i ha),U.from_base.eventually S.formula,
    U.from_base.eventually C.positive] with x h he ht
  change 0 < C.τ (project x) at ht
  change 0 < S.amount i x.1 at h
  have h₁ : C.offset (project x) = sign C.direction*C.τ (project x) := by
    rw [Clock.τ,side_mul,← mul_assoc,sign_inv,one_mul]; rfl
  have h₂ : Real.exp ((((S.output i).weight:ℝ)+1)*C.log x) =
      C.τ (project x)^((S.output i).weight:ℝ) * C.τ (project x) := by
    rw [add_mul,one_mul,Real.exp_add,Clock.log,Real.exp_log ht,Real.rpow_def_of_pos ht,mul_comm (Real.log _)]
  rw [h₁,he i,h₂]
  change (↑(sign C.direction*C.τ (project x)):ℂ) *
      (S.numerator i x.1*↑(C.τ (project x)^((S.output i).weight:ℝ))*S.shape (S.args (project x)) i) = _
  simp only [phase,Complex.ofReal_mul]
  have := Complex.ofReal_ne_zero.mpr h.ne'
  field_simp

end Scheme
end Hilbert16.Interior.Scene

