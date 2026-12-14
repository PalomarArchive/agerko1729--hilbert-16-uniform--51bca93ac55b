module

public import Hilbert16.Reexpansion.SchurBound

@[expose] public section

/-!
# Schur complement of an implicit rescaling or promotion (§8.5)

The logarithm of the width can depend on the old output,
the new height, the records, and an explicit parameter.
Only the derivative in the old output drops out.
-/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Reexpansion.Schur

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev Slot (E F : Type) := (E × ℝ) × (F × ℝ)

variable (P : E × ℝ → E × ℝ) (R : E × ℝ → F) (L : Slot E F → ℝ)
  (x : E × ℝ)

def record := fderiv ℝ R x (tangent (fderiv ℝ P x))
def arguments := (P x,R x,x.2)
def width := Real.exp (L (arguments P R x))
def feedback := fderiv ℝ L (arguments P R x) ((0,1),0,0)
def direct := fderiv ℝ L (arguments P R x) (0,0,1)
def error := fderiv ℝ L (arguments P R x) (0,record P R x,0)

variable {P R L x} {a : ℝ → ℝ} {c : ℝ}

structure Rule (P : E × ℝ → E × ℝ) (R : E × ℝ → F) (L : Slot E F → ℝ)
    (a : ℝ → ℝ) (x : E × ℝ) : Prop where
  map : DifferentiableAt ℝ P x
  data : DifferentiableAt ℝ R x
  log : DifferentiableAt ℝ L (arguments P R x)
  unit : IsUnit (left (fderiv ℝ P x))
  equation : ∀ᶠ y in 𝓝 x, (P y).2 = a y.2 * width P R L y

theorem Rule.identity (H : Rule P R L a x) (ha : HasDerivAt a c x.2) :
    (1 - (P x).2 * feedback P R L x) * sigma (fderiv ℝ P x) =
      width P R L x * (c + a x.2 * (direct P R L x + error P R L x)) := by
  let Q := fderiv ℝ P x
  let D := fderiv ℝ L (arguments P R x)
  let J := ContinuousLinearMap.snd ℝ E ℝ
  let M := Q.prod ((fderiv ℝ R x).prod J)
  have h₁ : HasFDerivAt (arguments P R) M x :=
    H.map.hasFDerivAt.prodMk (H.data.hasFDerivAt.prodMk J.hasFDerivAt)
  have h₂ := (H.log.hasFDerivAt.comp x h₁).exp
  have h₃ := (ha.comp_hasFDerivAt x J.hasFDerivAt).mul h₂
  have h₄ := (J.hasFDerivAt.comp x H.map.hasFDerivAt).unique (h₃.congr_of_eventuallyEq H.equation)
  have he := congrArg (fun U : (E × ℝ) →L[ℝ] ℝ => U (tangent Q)) h₄
  have hd : M (tangent Q) = sigma Q • (((0,1),0,0) : Slot E F) + (0,0,1) + (0,record P R x,0) := by
    change (Q (tangent Q),record P R x,(1:ℝ)) = _
    rw [fixed H.unit]
    simp [Q]
  change sigma Q = a x.2 * (width P R L x * D (M (tangent Q))) + width P R L x * (c * 1) at he
  rw [hd,map_add,map_add,map_smul] at he
  change sigma Q = a x.2 * (width P R L x * (sigma Q * feedback P R L x +
    direct P R L x + error P R L x)) + width P R L x * (c * 1) at he
  rw [H.equation.self_of_nhds]
  linear_combination he

theorem Rule.rescale (H : Rule P R L id x) (hd : direct P R L x = 0)
    (hn : 1 - (P x).2 * feedback P R L x ≠ 0) :
    sigma (fderiv ℝ P x) = width P R L x * (1 + x.2 * error P R L x) / (1 - (P x).2 * feedback P R L x) := by
  rw [eq_div_iff hn,mul_comm]
  simpa only [hd,zero_add,id_eq] using H.identity (hasDerivAt_id x.2)

theorem Rule.promote {ε : ℝ} (H : Rule P R L (fun _ => ε) x)
    (hn : 1 - (P x).2 * feedback P R L x ≠ 0) :
    sigma (fderiv ℝ P x) = (P x).2 * (direct P R L x + error P R L x) / (1 - (P x).2 * feedback P R L x) := by
  rw [eq_div_iff hn,mul_comm,H.identity (hasDerivAt_const x.2 ε),H.equation.self_of_nhds]
  ring

end Hilbert16.Reexpansion.Schur
