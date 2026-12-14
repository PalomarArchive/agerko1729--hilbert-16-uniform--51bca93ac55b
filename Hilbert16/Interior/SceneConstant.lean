module

public import Hilbert16.Interior.SceneIdentity
public import Hilbert16.Interior.SceneLog

@[expose] public section

/-! # A tested terminal family for the stationary case -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Dulac

variable {d : ℕ} {U : Generic (RegularField d)} (S : Stationary U RegularField.V)

theorem Stationary.still : ∀ᶠ x in U.tested, (x.1.V x.2).1 ≠ 0 ∧ speed S.A.state.sample x (x.1.V x.2) = 0 := by
  have hv := (Track.poly S.A.hd S.A.state.track).lift_nonzero S.valid
  have hh := equation.log S.motion hv
  filter_upwards [hh,U.from_base.eventually S.vanishes] with x hh h
  exact ⟨hh.1,by simpa [Field.value,Scalar.poly,h] using hh.2⟩

include S in
theorem Stationary.covered : covered U := by
  intro M hM
  let D := S.A.state
  let C := S.A.clock
  obtain ⟨A⟩ := C.represent_log.pair D.represent
  obtain ⟨b,hb⟩ := C.orientation (S.still.mono fun _ h => h.1)
  have h : ∀ᶠ x in U.tested, (x.1.V x.2).1 ≠ 0 ∧ A.agrees x ∧
      0 < speed C.log x (oriented b x.1.V x.2) ∧ transverse C.log D.sample x ∧
      speed D.sample x (oriented b x.1.V x.2) = 0 := by
    filter_upwards [S.still,A.exactAt,hb,Coordinate.cross C D] with x h₁ h₂ h₃ h₄
    refine ⟨h₁.1,h₂,h₃,h₄,?_⟩
    cases b <;> simp [oriented,speed_neg,D,h₁.2]
  obtain ⟨I,hi⟩ := U.patch h
  refine ⟨I.test,I.decides,I.supports,⟨A.param,A.pick,fun a x hx => (hi a x (interior_subset hx)).1,
    fun P g => ?_⟩⟩
  obtain ⟨T,hw,hT⟩ := identity_transfer (A.frame g) hM (A.framed g)
  refine ⟨1,fun _ => T,fun _ => hw,fun a p hp x y _ => ?_⟩
  let J := interior (region I.test a)
  have hj := fun q (hq : q ∈ J) => (hi a q (interior_subset hq)).2
  have he := fun q hq => (hj q hq).1
  have hR : (A.frame g).Regular p (oriented b a.V) J :=
    A.regular g hp isOpen_interior he (fun q _ => analytic_oriented a b q)
      (fun q hq => (hj q hq).2.1) (fun q hq => (hj q hq).2.2.1)
  have hv : ∀ q ∈ J, fderiv ℝ ((A.frame g).state p) q (oriented b a.V q) = 0 := by
    intro q hq
    rw [(A.derivative g hp isOpen_interior he hq _).2]
    exact (hj q hq).2.2.2
  refine ⟨J,Subset.rfl,0,?_⟩
  cases b
  · exact .inr (hT _ _ _ y x hR hv)
  exact .inl (hT _ _ _ x y hR hv)

end Hilbert16.Interior.Scene
