module

public import Hilbert16.Interior.SceneReal

@[expose] public section

/-! # Affine moving states and their velocity along a planar field -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Dulac Projection

variable {α : Type} (U : Generic α)

structure Coordinate where
  slope : RealAt α
  offset : RealAt α
  hs : RealExpr U slope
  ho : RealExpr U offset
  active : ∀ᶠ z in U.base, slope z ≠ 0

namespace Coordinate
variable {U} (D : Coordinate U)

def val (z : Line α) (y : ℝ) := D.slope z*y + D.offset z

def speed (z : Line α) (y : ℝ) (v : Plane) :=
  v.1 * (dx D.slope z*y + dx D.offset z) + D.slope z*v.2

def sample (w : Point α) := D.val (project w) w.2.2

theorem traces : ∃ I : Ribbon U, Known (whereAt square (fun p z => z.1 ∈ I.area p))
    (fun p z => D.val (p,z.1) z.2) ∧ ∀ p x, x ∈ I.area p → D.slope (p,x) ≠ 0 := by
  obtain ⟨I,hI⟩ := D.hs.trace.pair D.ho.trace
  obtain ⟨J,hJ⟩ := U.ribbon D.active
  let K := I.inter J
  have h := (Known.ident encoded).fst.interval K.area K.open' K.connected
  have ht := Known.ident h.yes
  have hw := ht.fst.compose hI (fun _ _ h => h.2.1)
  exact ⟨K,(hw.fst.mul ht.snd).add hw.snd,fun p x h => hJ p x h.2⟩

theorem nonzero : ∀ᶠ z in U.filter, D.sample z ≠ 0 := by
  obtain ⟨I,hI,hs⟩ := D.traces
  have h := (Known.ident encoded).fst.interval I.area I.open' I.connected
  have he := h.nest (hI.eq (Known.const h.yes 0))
  have hh := U.graph he (fun p x => -D.offset (p,x)/D.slope (p,x)) (fun p z h => by
    apply (eq_div_iff (hs p z.1 h.1)).mpr
    have ht : D.slope (p,z.1)*z.2 + D.offset (p,z.1) = 0 := h.2
    linarith)
  filter_upwards [hh,show ∀ᶠ (z : Point α) in U.filter, z.2.1 ∈ I.area z.1 from I.physical] with z h₁ h₂
  exact fun h => h₁ ⟨h₂,h⟩

def transform {c s : RealAt α} (hc : RealExpr U c) (hs : RealExpr U s)
    (hn : ∀ᶠ z in U.base, s z ≠ 0) : Coordinate U :=
  ⟨D.slope/s,(D.offset-c)/s,D.hs.div hs,(D.ho.sub hc).div hs,
    (D.active.and hn).mono fun _ h => div_ne_zero h.1 h.2⟩

variable {c s : RealAt α} (hc : RealExpr U c) (hs : RealExpr U s)
  (hn : ∀ᶠ z in U.base, s z ≠ 0)

theorem transform_val (z : Line α) (y : ℝ) :
    (D.transform hc hs hn).val z y = (D.val z y-c z)/s z := by
  simp only [val,transform,Pi.div_apply,Pi.sub_apply]
  ring

theorem transform_speed :
    ∀ᶠ z in U.base, ∀ (y : ℝ) (v : Plane),
      s z*(D.transform hc hs hn).speed z y v =
        D.speed z y v - v.1*(dx c z+dx s z*(D.transform hc hs hn).val z y) := by
  filter_upwards [D.hs.hasDeriv,D.ho.hasDeriv,hc.hasDeriv,hs.hasDeriv,hn] with z ha hb hc' hs' hn' y v
  have h₁ : dx (D.slope/s) z = (dx D.slope z*s z-D.slope z*dx s z)/s z^2 := (ha.div hs' hn').deriv
  have h₂ : dx ((D.offset-c)/s) z = ((dx D.offset z-dx c z)*s z-(D.offset z-c z)*dx s z)/s z^2 :=
    ((hb.sub hc').div hs' hn').deriv
  simp only [speed,val,transform,h₁,h₂,Pi.div_apply,Pi.sub_apply]
  field_simp
  ring

theorem along :
    ∀ᶠ z in U.base, ∀ (γ : ℝ → Plane) (v : Plane) (t : ℝ), (γ t).1 = z.2 → HasDerivAt γ v t →
      HasDerivAt (fun s => D.val (z.1,(γ s).1) (γ s).2) (D.speed z (γ t).2 v) t := by
  filter_upwards [D.hs.hasDeriv,D.ho.hasDeriv] with z h₁ h₂ γ v t ht hd
  have ha := (h₁.comp_of_eq t hd.fst ht.symm).mul hd.snd
  have hb := h₂.comp_of_eq t hd.fst ht.symm
  have h : D.speed z (γ t).2 v = dx D.slope z*v.1*(γ t).2+D.slope (z.1,(γ t).1)*v.2+dx D.offset z*v.1 := by
    rw [ht]; unfold speed; ring
  rw [h]
  exact ha.add hb

end Coordinate
end Hilbert16.Interior.Scene

