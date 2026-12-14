module

public import Hilbert16.Interior.SceneQuotient

@[expose] public section

/-! # The polynomial flow obeys the prepared analytic equation -/

noncomputable section
open Set Filter
open scoped Topology ComplexConjugate
namespace Hilbert16.Interior.Scene
open Scalar Diagonal Dulac

variable {α : Type} {U : Generic α} {V : α → Plane → Plane} {m : ℕ}
  {A : Field U m} {N : A.Node} (B : Packet U A.baseGain A.coeffs N.coeffs)

theorem Field.Node.valid (N : A.Node) : ∀ᶠ x in U.tested, A.valid (project x) (A.state.sample x) := by
  have hd : Tendsto (A.den ∘ project) U.tested (𝓝 N.d) :=
    tendsto_pi_nhds.mpr fun i => (A.hd i).lim (tendsto_pi_nhds.mp N.den_limit i)
  have h := (analytic_poly (N.d,(N.y:ℂ))).continuousAt.tendsto.comp
    (hd.prodMk_nhds (Complex.continuous_ofReal.continuousAt.tendsto.comp (A.state.track.lift N.state_limit)))
  exact h.eventually_ne N.regular

def Packet.price (x : Point α) := B.amplitude x.1*Real.exp ((B.weight:ℝ)*B.clock.log x)

theorem Packet.equation (h : A.trueFor V) :
    ∀ᶠ x in U.tested, (V x.1 x.2).1 ≠ 0 ∧ speed A.state.sample x (V x.1 x.2) =
      B.price x*B.kernel (B.D.current x,A.state.sample x)*speed B.clock.log x (V x.1 x.2) := by
  filter_upwards [Scene.equation.log h N.valid,A.clock.log_deriv,B.clock.log_deriv,
    B.coeff,B.gain,U.from_base.eventually A.clock.valid,U.from_base.eventually B.clock.valid]
    with x h ho ht he hg ha hb
  let z := project x
  let v := V x.1 x.2
  let y := A.state.sample x
  let w := B.D.current x
  have hn : A.num z = B.array true w := funext fun i => he (true,i)
  have hd : A.den z = B.array false w := funext fun i => he (false,i)
  have hp : ↑(B.clock.offset z/A.clock.offset z)*A.value z y =
      (B.price x:ℂ)*quotient (B.unit w) (B.array true w) (B.array false w) y := by
    unfold Field.value quotient
    rw [← hn,← hd,Complex.ofReal_div]
    change (B.clock.offset z:ℂ)*(A.gain z/A.clock.offset z) = (B.price x:ℂ)*B.unit w at hg
    linear_combination (poly (A.num z) y / poly (A.den z) y)*hg
  have hq : (B.clock.offset z/A.clock.offset z)*(A.value z y).re = B.price x*B.kernel (w,y) := by
    simpa only [Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero,kernel] using
      congrArg Complex.re hp
  refine ⟨h.1,?_⟩
  rw [h.2,ho.2,ht.2]
  change (A.value z y).re*(v.1/A.clock.offset z) = B.price x*B.kernel (w,y)*(v.1/B.clock.offset z)
  rw [← hq]
  change B.clock.offset z ≠ 0 at hb
  field_simp

end Hilbert16.Interior.Scene

