module

public import Hilbert16.Interior.RootAction
public import Hilbert16.Interior.ScenePacket
public import Hilbert16.Interior.SceneScalar

@[expose] public section

/-! # The analytic limiting unit of a regular scalar box -/

noncomputable section
open Set Filter
open scoped Topology ComplexConjugate
namespace Hilbert16.Interior.Scene
open Scalar Diagonal Dulac

variable {α ι : Type} [Fintype ι] {U : Generic α}
  {g : ScalarAt α} {f : ι → ScalarAt α} {p : ι → ℂ} {m : ℕ}

theorem Packet.real (B : Packet U g f p) (hr : ∀ᶠ z in U.line, conj (g z) = g z) :
    conj (B.unit (B.D.point,0)) = B.unit (B.D.point,0) := by
  have h := B.analytic_unit.continuousAt.tendsto.comp B.D.current_limit
  refine real_limit (F := U.filter) (h.mono_left U.tested_le) ?_
  filter_upwards [show ∀ᶠ x in U.filter, conj (g (project x)) = g (project x) from hr,
    B.positive.filter_mono U.tested_le,B.gain.filter_mono U.tested_le] with x hr ha he
  have hc := congrArg conj he
  simp only [map_mul,Complex.conj_ofReal,hr] at hc
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (mul_pos ha (Real.exp_pos _)).ne') (hc.symm.trans he)

namespace Field

variable (A : Field U m)
def baseGain (z : Line α) := A.gain z/A.clock.offset z

theorem baseGain_ne : ∀ᶠ z in U.base, A.baseGain z ≠ 0 :=
  (A.active.and A.clock.valid).mono fun _ h => div_ne_zero h.1 (Complex.ofReal_ne_zero.mpr h.2)

theorem baseGain_real : ∀ᶠ z in U.line, conj (A.baseGain z) = A.baseGain z := by
  filter_upwards [A.real] with z h
  simp [baseGain,h.1]

def coeffs (i : Bool × Fin (m+1)) (z : Line α) := if i.1 then A.num z i.2 else A.den z i.2

variable {A}
def Node.coeffs (N : A.Node) (i : Bool × Fin (m+1)) := if i.1 then N.n i.2 else N.d i.2

theorem Node.packet (N : A.Node) : Nonempty (Packet U A.baseGain A.coeffs N.coeffs) := by
  refine Scene.packet (A.hg.div A.clock.expr_offset.expr) A.baseGain_ne ?_ ?_
  · rintro ⟨b,i⟩
    cases b
    · exact A.hd i
    exact A.hn i
  rintro ⟨b,i⟩
  cases b
  · exact tendsto_pi_nhds.mp N.den_limit i
  exact tendsto_pi_nhds.mp N.num_limit i

end Field

namespace Packet
variable {A : Field U m} {N : A.Node} (B : Packet U A.baseGain A.coeffs N.coeffs)

abbrev W := Space (B.J → ℂ) (Profiles.count B.J)
def array (b : Bool) (w : B.W) (i : Fin (m+1)) := B.shape w (b,i)
def kernel (w : B.W × ℝ) := (quotient (B.unit w.1) (B.array true w.1) (B.array false w.1) w.2).re

theorem array_num : B.array true (B.D.point,0) = N.n := funext fun i => congrFun B.anchor (true,i)
theorem array_den : B.array false (B.D.point,0) = N.d := funext fun i => congrFun B.anchor (false,i)

theorem analytic_kernel : AnalyticAt ℝ B.kernel ((B.D.point,0),N.y) := by
  let x : B.W × ℝ := ((B.D.point,0),N.y)
  have h (b) : AnalyticAt ℝ (B.array b) x.1 := AnalyticAt.pi fun i => analyticAt_pi_iff.mp B.analytic_shape (b,i)
  have ht : AnalyticAt ℝ (fun w : B.W × ℝ => (w.2:ℂ)) x := (Complex.ofRealCLM.analyticAt _).comp analyticAt_snd
  have hf (b) : AnalyticAt ℝ (fun w : B.W × ℝ => poly (B.array b w.1) w.2) x :=
    ((analytic_poly _).restrictScalars (𝕜 := ℝ)).comp (((h b).comp analyticAt_fst).prod ht)
  have hd : poly (B.array false x.1) x.2 ≠ 0 := by unfold x; rw [array_den]; exact N.regular
  exact (Complex.reCLM.analyticAt _).comp
    (((B.analytic_unit.comp_of_eq (analyticAt_fst (p := x)) rfl).mul (hf true)).div (hf false) hd)

theorem regular_kernel (h : poly N.n N.y ≠ 0 ∨ deriv (poly N.n) N.y ≠ 0) :
    B.kernel ((B.D.point,0),N.y) ≠ 0 ∨ Root.slope B.kernel ((B.D.point,0),N.y) ≠ 0 := by
  have hn := real_vector_limit N.num_limit (A.real.mono fun _ h => h.2.1)
  have hd := real_vector_limit N.den_limit (A.real.mono fun _ h => h.2.2)
  simpa only [Root.slope,kernel,array_num,array_den] using
    (quotient_simple (B.real A.baseGain_real) hn hd B.active N.regular h)

end Packet
end Hilbert16.Interior.Scene
