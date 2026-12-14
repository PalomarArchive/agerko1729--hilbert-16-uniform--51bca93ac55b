module

public import Hilbert16.Interior.SceneMap

@[expose] public section

/-! # The identity transfer for a stationary scalar coordinate -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior
open Dulac

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (D : Frame P)

namespace Frame

def current (w : (P × Plane) × Plane) := (w.1.1,w.2)

theorem analytic_current (w : (P × Plane) × Plane) : AnalyticAt ℝ current w :=
  (analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd

def centered : Frame (P × Plane) where
  region := both (D.region.pull Prod.fst (fun _ => analyticAt_fst)) (D.region.pull current analytic_current)
  t w := D.t (current w)
  z w := D.z (current w) - D.z w.1
  analytic_t w h := (D.analytic_t _ ((mem_both _ _ _).mp h).2).comp (analytic_current w)
  analytic_z w h := ((D.analytic_z _ ((mem_both _ _ _).mp h).2).comp (analytic_current w)).sub
    ((D.analytic_z _ ((mem_both _ _ _).mp h).1).comp analyticAt_fst)

theorem center_derivative (p : P) (x y : Plane) :
    fderiv ℝ (D.centered.state (p,x)) y = fderiv ℝ (D.state p) y := by
  change fderiv ℝ (fun y => D.state p y-D.state p x) y = _
  rw [fderiv_sub_const]

variable {D}
theorem Regular.centered {p : P} {V : Plane → Plane} {S : Set Plane} (h : D.Regular p V S)
    {x : Plane} (hx : x ∈ S) : D.centered.Regular (p,x) V S := by
  refine ⟨h.open_U,fun y hy => (mem_both _ _ _).mpr ⟨h.sub _ hx,h.sub _ hy⟩,h.av,h.inc,fun y hy => ?_⟩
  rw [center_derivative]
  exact h.transverse _ hy

end Frame

namespace Bridge.Framed

variable {D} [FiniteDimensional ℝ P]

theorem centered (h : Framed D) : Framed D.centered := by
  have k (U : Set ((P × Plane) × Plane)) : Formula U Frame.current := Code.first.fst.pair Code.second
  have hj (x) (hx : x ∈ D.centered.region.U) := (mem_both _ _ _).mp hx
  exact ⟨(h.region.pull (ha := fun _ => analyticAt_fst) Code.first).both
    (h.region.pull (ha := Frame.analytic_current) (k _)),h.t.comp (k _) (fun x hx => (hj x hx).2),
    (h.z.comp (k _) (fun x hx => (hj x hx).2)).sub (h.z.comp Code.first (fun x hx => (hj x hx).1))⟩

theorem center_input (h : Framed D) : Formula (Prod.fst '' D.centered.region.U) D.z :=
  h.z.mono (by rintro _ ⟨x,hx,rfl⟩; exact ((mem_both _ _ _).mp hx).1)

end Bridge.Framed

namespace Scene

def zeroBox : Box ℝ 0 :=
  ⟨⟨Fin.elim0,Fin.elim0,fun i => Fin.elim0 i⟩,false,false,1,zero_lt_one,fun _ => 0⟩

theorem identity_transfer [FiniteDimensional ℝ P] {M : Set Bridge.Atom} (hM : Bridge.Supply M)
    (hD : Bridge.Framed D) :
    ∃ T : Terminal P, Bridge.WrittenEntry M T.entry ∧ ∀ p V S x y, D.Regular p V S →
      (∀ q ∈ S, fderiv ℝ (D.state p) q (V q) = 0) → T.entry.test p V S x y := by
  obtain ⟨O,K,ρ,A,ho,hm,hc⟩ := hM.box (pack ℝ) zeroBox (p := 0)
    ⟨fun i => Fin.elim0 i,1,by simp [zeroBox]⟩ analyticAt_const
  let L : Box.Label P ℝ 0 := ⟨zeroBox,O,_,_,_,A,D.centered,fun _ => (0,0,0),fun _ _ => analyticAt_const⟩
  refine ⟨.small (pack ℝ) 0 L,Bridge.small L hD.centered (.const _) hm hc,fun p V S x y h hv => ?_⟩
  have hz (u : Plane) : ‖L.B.X (L.g (p,x)) (L.D.time (p,x) u)‖ < L.A.cap := by
    rw [show L.B.X _ _ = 0 from Subsingleton.elim _ _,norm_zero]
    exact A.pos
  refine ⟨?_,ho,?_,hz x,hz y,?_⟩
  · refine fun u hu => ⟨h.centered hu,fun q hq _ => ?_⟩
    simp only [L,Frame.center_derivative,hv q hq,Box.gain,zero_mul]
  · have he : L.peakGain p x y = 0 := by simp [Box.Label.peakGain,Box.amount,Box.gain,L]
    change zeroBox.Gains (L.D.length (p,x) (x,y)) (L.peakGain p x y) A.cap
    rw [he]
    exact zeroBox.gains_of_zero A.pos
  change |D.state p x-D.state p x| < A.cap
  simpa only [sub_self,abs_zero] using A.pos

end Scene
end Hilbert16.Interior
