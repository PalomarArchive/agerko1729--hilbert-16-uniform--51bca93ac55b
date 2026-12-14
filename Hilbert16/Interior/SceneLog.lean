module

public import Hilbert16.Interior.SceneRealize
public import Hilbert16.Interior.SceneFrame

@[expose] public section

/-! # Logarithmic time and the scalar Euler equation on tested loci -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Dulac Base

variable {α : Type} {U : Generic α} (C : Clock U) (D : Coordinate U)

def Clock.log (x : Point α) := Real.log (C.τ (project x))

theorem Clock.represent_log : Realized U C.log := C.represent.log (U.from_base.eventually C.positive)

theorem Clock.log_deriv : ∀ᶠ x in U.tested, DifferentiableAt ℝ (fun q => C.log (x.1,q)) x.2 ∧
    ∀ v, speed C.log x v = v.1/C.offset (project x) := by
  filter_upwards [U.from_base.eventually C.positive] with x hx
  let f := fun t : ℝ => Real.log (Base.side C.direction (C.center x.1) t)
  have h : HasDerivAt f (C.offset (project x))⁻¹ x.2.1 := by
    unfold f
    simp only [side_mul]
    have hn : sign C.direction ≠ 0 := by unfold sign; split <;> norm_num
    have hp : sign C.direction*(x.2.1-C.center x.1) ≠ 0 := by rw [← side_mul]; exact hx.ne'
    have hv := (((hasDerivAt_id x.2.1).sub_const (C.center x.1)).const_mul (sign C.direction)).log hp
    exact hv.congr_deriv (by simp only [offset,project,id_eq,mul_div_mul_left _ _ hn,one_div])
  have ha : DifferentiableAt ℝ (fun q => C.log (x.1,q)) x.2 :=
    h.differentiableAt.comp _ differentiableAt_fst
  refine ⟨ha,fun v => speed_of_path ha ?_⟩
  exact (h.comp_of_eq _ (path_deriv x.2 v).fst (congrArg Prod.fst (path_zero ..)).symm).congr_deriv
    (div_eq_inv_mul ..).symm

theorem Coordinate.differential : ∀ᶠ x in U.tested, DifferentiableAt ℝ (fun q => D.sample (x.1,q)) x.2 ∧
    ∀ v, Scene.speed D.sample x v = D.speed (project x) x.2.2 v := by
  filter_upwards [U.from_base.eventually D.hs.hasDeriv,U.from_base.eventually D.ho.hasDeriv,
    U.from_base.eventually D.along] with x hs ho hd
  change HasDerivAt (fun t => D.slope (x.1,t)) (dx D.slope (project x)) x.2.1 at hs
  change HasDerivAt (fun t => D.offset (x.1,t)) (dx D.offset (project x)) x.2.1 at ho
  have ha : DifferentiableAt ℝ (fun q => D.sample (x.1,q)) x.2 :=
    ((hs.differentiableAt.comp _ differentiableAt_fst).mul differentiableAt_snd).add
      (ho.differentiableAt.comp _ differentiableAt_fst)
  refine ⟨ha,fun v => speed_of_path ha ?_⟩
  have h := hd _ _ _ (congrArg Prod.fst (path_zero x.2 v)) (path_deriv x.2 v)
  rw [path_zero] at h
  exact h

theorem Coordinate.cross : ∀ᶠ x in U.tested, transverse C.log D.sample x := by
  filter_upwards [C.log_deriv,D.differential,U.from_base.eventually D.active] with x hl hs ha
  refine ⟨(0,1),by simp [hl.2],?_⟩
  rw [hs.2]
  simpa [Coordinate.speed] using ha

variable {C D} {f : Line α → ℝ → ℂ} {P : Line α → ℝ → Prop} {V : α → Plane → Plane}

theorem equation.log (h : equation V C D f P) (hp : ∀ᶠ x in U.tested, P (project x) (D.sample x)) :
    ∀ᶠ x in U.tested, (V x.1 x.2).1 ≠ 0 ∧
      speed D.sample x (V x.1 x.2) = (f (project x) (D.sample x)).re * speed C.log x (V x.1 x.2) := by
  filter_upwards [U.from_base.eventually h,hp,C.log_deriv,D.differential,U.from_base.eventually C.valid] with x h hp ht hs hn
  obtain ⟨hv,he⟩ := h x.2.2 hp
  change (V x.1 x.2).1 ≠ 0 at hv
  change (↑(C.offset (project x)*D.speed (project x) x.2.2 (V x.1 x.2)/(V x.1 x.2).1):ℂ)
    = f (project x) (D.sample x) at he
  refine ⟨hv,?_⟩
  rw [hs.2,ht.2,← he,Complex.ofReal_re]
  field_simp

theorem Clock.orientation {d : ℕ} {U : Generic (RegularField d)} (C : Clock U)
    (hv : ∀ᶠ x in U.tested, (x.1.V x.2).1 ≠ 0) :
    ∃ b, ∀ᶠ x in U.tested, 0 < speed C.log x (oriented b x.1.V x.2) := by
  let f := fun x : Point (RegularField d) => (x.1.V x.2).1/C.offset (project x)
  have h : Track U f := (track_horizontal U).div C.expr_offset.trace.track
  have hn : ∀ᶠ x in U.tested, f x ≠ 0 := (hv.and (U.from_base.eventually C.valid)).mono fun _ h => div_ne_zero h.1 h.2
  obtain ⟨b,hb⟩ := h.sign (hn.filter_mono U.tested_le)
  refine ⟨b,?_⟩
  filter_upwards [C.log_deriv,hb] with x ht hb
  cases b <;> simpa [sign,f,oriented,ht.2,neg_div] using hb

end Hilbert16.Interior.Scene
