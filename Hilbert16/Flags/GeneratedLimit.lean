module

public import Hilbert16.Flags.Convergent
public import Hilbert16.Elimination.Leading

@[expose] public section

/-! Signed asymptotics of analytic monomial combinations in a real flag box. -/

noncomputable section
open Function Filter Set Metric Topology
namespace Hilbert16.Elimination.Scales
open Flags Flags.Generated
variable {B : Box} {n : ℕ} (D : Scales B n)

def character : Multiplicative (Exponent n) →* B.Scalar where
  toFun a := D.monomial a.toAdd
  map_one' := D.one
  map_mul' _ _ := D.add _ _

variable {P I : Type*} [Fintype P] [Fintype I] (A : Generators n P I)
  (F : P → Space B.Y I ℝ → ℝ)

def generated : B.Scalar := fun q => A.read D.character F q.2 q

omit [Fintype I] in
theorem normalize_generated (a : Exponent n) :
    D.normalize a (D.generated A F) =
    fun q => D.character (.ofAdd (-a)) q * A.read D.character F q.2 q := by
  ext q
  change A.read _ _ _ _ / Real.exp (-D.charge a q) = Real.exp (-D.charge (-a) q) * _
  rw [charge_neg, Pi.neg_apply, Real.exp_neg, neg_neg, div_eq_inv_mul, inv_inv]

variable {F} (T : Flags.Generated.Expansion B.b F)

theorem generated_first (h : T.array A ≠ 0) : Nonempty (D.First (D.generated A F)) := by
  obtain ⟨a,hn,hz⟩ := Series.exists_leading h
  refine ⟨⟨a,T.coeff A a,T.center A a,
    fun he => hn ((AnalyticGerm.of_eq_zero (T.center A a)).mpr he),?_⟩⟩
  rw [normalize_generated]
  filter_upwards [ball_mem_nhds B.b T.pos] with y hy
  exact T.scaled_limit A D.character (fun _ he => D.small he y) hy tendsto_snd hz

theorem generated_zero (h : T.array A = 0) :
    ∀ᶠ y in 𝓝 B.b, D.generated A F =ᶠ[B.free ×ˢ 𝓝 y] 0 := by
  filter_upwards [ball_mem_nhds B.b T.pos] with y hy
  exact T.zero_eventually A D.character (fun _ he => D.small he y) hy tendsto_snd h

theorem generated_asymptotic (hf : ∀ p, AnalyticAt ℝ (F p) (B.b,0)) :
    D.Asymptotic (D.generated A F) := by
  classical
  obtain ⟨T⟩ := exists_expansion hf
  by_cases h : T.array A = 0
  · exact Or.inl ((D.generated_zero A T h).mono (fun _ he => tendsto_const_nhds.congr' he.symm))
  exact Or.inr (D.generated_first A T h)

end Hilbert16.Elimination.Scales
