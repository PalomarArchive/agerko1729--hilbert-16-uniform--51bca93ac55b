module

public import Hilbert16.Flags.JetCommutator
public import Hilbert16.Flags.Drifting.Norm

@[expose] public section

/-! A holomorphic comparison germ through one more
order controls the Wirtinger jets of the actual root. -/

noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.JetRoot
open Implicit CauchyGreen
variable {α : Type} {l : Filter α} {V W : α → ℝ} {x : α → ℂ}
  {s : α → ℂ → ℂ} {K G : α → ℂ × ℂ → ℂ} {N : ℕ}
local notation "J" => ContinuousLinearMap.mul ℝ ℂ Complex.I

lemma hol_comm {f : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hf : DifferentiableAt ℂ f z) :
    comm J J (dp f z) = 0 ∧ comm J J (ds f z) = 0 := by
  have h (w : ℂ × ℂ) : fderiv ℝ f z (I • w) = I * fderiv ℝ f z w := by
    rw [hf.fderiv_restrictScalars ℝ];exact map_smul (fderiv ℂ f z) _ _
  constructor
  · ext v
    change fderiv ℝ f z (I*v,0) - I*fderiv ℝ f z (v,0) = 0
    rw [sub_eq_zero]
    simpa using h (v,0)
  ext v
  change fderiv ℝ f z (0,I*v) - I*fderiv ℝ f z (0,v) = 0
  rw [sub_eq_zero]
  simpa using h (0,v)

theorem scalar (h : JetRoot l V N K s x)
    (hg : ∀ᶠ a in l,AnalyticAt ℂ (G a) (x a,s a (x a)))
    (he : JetLoss l V W (N+1) (fun a => K a-G a) (fun a => (x a,s a (x a)))) :
    JetLoss l V W N (fun a => dbar (s a)) x := by
  have ha := h.defect J J (hg.mono fun _ h => h.eventually_analyticAt.mono fun _ h =>
    ⟨h.differentiableAt.restrictScalars ℝ,hol_comm h.differentiableAt⟩) he
  let A := (-2*I)⁻¹ • ContinuousLinearMap.apply ℝ ℂ (1:ℂ)
  apply (ha.linear h.late A).congr
  refine .of_forall fun a => .of_forall fun z => ?_
  change (-2*I)⁻¹ * comm J J (fderiv ℝ (s a) z) 1 = dbar (s a) z
  have hh := comm_one (s a) z
  dsimp only at hh
  rw [hh,← mul_assoc,inv_mul_cancel₀ (mul_ne_zero (by norm_num) I_ne_zero),one_mul]

end Hilbert16.Flags.JetRoot

