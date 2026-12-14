module

public import Hilbert16.Interior.SceneLocal

@[expose] public section

/-! # Planar limits of scalar powers and polynomial data -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Projection Dulac Scalar

variable {α : Type} {U : Generic α} {m : ℕ}

namespace Track
variable {f g : Point α → ℝ} {z w : Point α → ℂ}

theorem cmul (h : Track U z) (k : Track U w) : Track U (z*w) := by
  obtain ⟨I,hi⟩ := h.pair k
  exact ⟨I,hi.fst.cmul hi.snd⟩

theorem mul (h : Track U f) (k : Track U g) : Track U (f*g) := by
  obtain ⟨I,hi⟩ := h.pair k
  exact ⟨I,hi.fst.mul hi.snd⟩

theorem div (h : Track U f) (k : Track U g) : Track U (f/g) := by
  obtain ⟨I,hi⟩ := h.pair k
  exact ⟨I,hi.fst.div hi.snd⟩

theorem zpow (h : Track U f) (n : ℤ) : Track U (fun x => f x^n) := by
  obtain ⟨I,hi⟩ := h
  exact ⟨I,hi.zpow n⟩

theorem cast (h : Track U f) : Track U (fun x => (f x:ℂ)) := by
  obtain ⟨I,hi⟩ := h
  exact ⟨I,hi.ofReal⟩

theorem re (h : Track U z) : Track U (fun x => (z x).re) := by
  obtain ⟨I,hi⟩ := h
  exact ⟨I,hi.re⟩

theorem lift_nonzero (h : Track U z) (he : ∀ᶠ x in U.filter, z x ≠ 0) :
    ∀ᶠ x in U.tested, z x ≠ 0 := by
  obtain ⟨T,ht⟩ := h
  exact ⟨T.restrict ht.ceq.not he,fun _ hx => hx.2.2⟩

theorem sign (h : Track U f) (he : ∀ᶠ x in U.filter, f x ≠ 0) :
    ∃ b : Bool, ∀ᶠ x in U.tested, 0 < Scene.sign b*f x := by
  by_cases hp : ∀ᶠ x in U.filter, 0 < f x
  · exact ⟨true,by simpa [Scene.sign] using (const U 0).lift_lt h hp⟩
  have hn := (he.and (Ultrafilter.eventually_not.mpr hp)).mono fun _ h => lt_of_le_of_ne (le_of_not_gt h.2) h.1
  exact ⟨false,by simpa [Scene.sign] using h.lift_lt (const U 0) hn⟩

theorem poly {a : Line α → Coeff m} (ha : ∀ i, Expr U (fun z => a z i))
    (h : Track U f) : Track U (fun x => Scalar.poly (a (project x)) (f x)) := by
  let v := fun k x => a (project x) k * (f x:ℂ)^k.val
  have hv (k) : Track U (v k) := by
    have h₁ := (ha k).control.trace.track.cmul ((h.zpow (k.val:ℤ)).cast)
    change Track U (fun x => a (project x) k * ↑(f x^(k.val:ℤ))) at h₁
    simpa only [v,zpow_natCast,Complex.ofReal_pow] using h₁
  have hs (s : Finset (Fin (m+1))) : Track U (fun x => ∑ k ∈ s, v k x) := by
    induction s using Finset.induction_on with
    | empty => simpa using const U (0:ℂ)
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      obtain ⟨I,hI⟩ := (hv i).pair ih
      exact ⟨I,hI.fst.add hI.snd⟩
  exact hs Finset.univ

end Track

theorem track_horizontal {d : ℕ} (U : Generic (RegularField d)) :
    Track U (fun x => (x.1.V x.2).1) := by
  let p := fun a : RegularField d => (data d a.val.1 a.val.2).1
  have h : Track U (fun x => x.2.2) := ⟨Patch.whole U,(Known.ident (Patch.whole U).decides.yes).snd⟩
  have he := (Track.poly (expr_horizontal U p) h).re
  convert he using 1
  funext x
  unfold horizontal
  rw [Poles.specialized,Complex.ofReal_re]
  exact congrArg Prod.fst (congrFun (data_correct x.1.property.1 x.1.property.2.1).symm x.2)

theorem Coordinate.nz (D : Coordinate U) : ∀ᶠ x in U.tested, D.sample x ≠ 0 :=
  D.track.lift_ne D.nonzero

theorem Expr.lim {f : ScalarAt α} (h : Expr U f) {l : ℂ} (he : Tendsto f U.line (𝓝 l)) :
    Tendsto (f ∘ project) U.tested (𝓝 l) := h.control.trace.track.lift_complex he

theorem Scheme.lim {ι : Type} [Fintype ι] {C : Clock U} {f : ι → ScalarAt α} (S : Scheme C f) :
    Tendsto (S.args ∘ project) U.tested (𝓝 S.point) :=
  tendsto_pi_nhds.mpr fun i => (C.expr (S.input i)).lim (S.converges i)

end Hilbert16.Interior.Scene

