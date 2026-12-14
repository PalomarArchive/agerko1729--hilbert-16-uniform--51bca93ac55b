module

public import Hilbert16.Insertion.First.Return
public import Hilbert16.Insertion.SharpWeight

@[expose] public section

/-! Rates of the outer width, its reciprocal and the pivot.
They hold on arbitrary families approaching the independent chart. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion

variable {V E H : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {l : Filter V} {q : Filter E} {f : V → E} {g : E → H}

theorem Core.germ [CompleteSpace E] {h : V → E} (hf : Core l f)
    (he : ∀ᶠ z in l, f =ᶠ[𝓝 z] h) : Core l h := by
  refine .of_rates ((he.and hf.analytic).mono fun _ hi => hi.2.congr hi.1) ?_
  exact fun _ hp _ hu _ => (hf.rate (tendsto_id'.mpr hp) hu).congr (he.filter_mono hp)

variable {ι : Type*} {r : Filter ι} {U : ι → ℝ} {z : ι → V} {a : ℝ} {u : V → ℝ}

theorem BoundedRoots.rates (h : BoundedRoots l u) (hz : Tendsto z r l) (hu : Tendsto U r atTop)
    (hv : Sharp r U a (u ∘ z)) : JetTest.Rates r U z a u ∧ JetTest.Rates r U z (-a) u⁻¹ := by
  have he (k) : ∀ n : ℕ, 0 < n → ∃ g : V → ℝ, g^n = u ∧ JetRate r U z 0 k 0 g := by
    intro n hn
    obtain ⟨g,hg,ht⟩ := h n hn
    exact ⟨g,hg,ht.rate hz hu⟩
  exact ⟨fun k => many_roots hu hv.rate (he k),fun k => inverse_roots hu hv.nonzero hv.inverse (he k)⟩

theorem Floor.sharp_clock (M : Floor r) : Sharp r (clock M) 1 M.r :=
  sharp_of_log (time M) M.pos (tendsto_const_nhds.congr'
    (((time M).eventually_gt_atTop 0).mono fun _ hi => (div_self hi.ne').symm))

end Hilbert16.Insertion

namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) {α : Type} {D : System α}
    (W : Workspace C.lower D) (c : W.slots.V × W.P) (σ : ℕ → ℕ)
    (hs : StrictMono σ) (x : ℕ → (C.upper W).Inputs)

namespace Start
variable {C W c σ hs x} (P : C.Start W c σ hs x)

namespace Return
variable {P} (S : P.Return)

variable {ι : Type*} {r : Filter ι} {U : ι → ℝ} {z : ι → S.Y.points} {b : ℝ}

theorem height_core : Core S.Y.box.ranges S.height :=
  (S.roots.core.smul S.ratio_core).germ (eventually_bind.mp S.equation.symm)

theorem input_affine : AffineCore S.Y.box.ranges S.input := .block S.rest S.height_core

theorem height_rates (hz : Tendsto z r S.Y.box.ranges) (hu : Tendsto U r atTop)
    (hv : Sharp r U b (S.width ∘ z)) : JetTest.Rates r U z b S.height := by
  intro k
  have ht := ((S.roots.rates hz hu hv).1 k).bilin (S.ratio_core.rate hz hu) hu (ContinuousLinearMap.mul ℝ ℝ)
  rw [add_zero] at ht
  exact ht.congr (hz.eventually (eventually_bind.mp S.equation.symm))

theorem ratio_eq : (S.height / S.width) =ᶠ[S.Y.box.nearby] S.ratio := by
  filter_upwards [S.equation] with z hz
  rw [Pi.div_apply,hz,mul_div_cancel_left₀ _ (S.pos z).ne']

def floor : HitFloor := ⟨S.width ∘ S.Y.box.atHit,Eventually.of_forall fun _ => S.pos _,S.small.comp S.Y.box.hits⟩

theorem width_rates :
    JetTest.Rates atTop (clock S.floor) S.Y.box.atHit 1 S.width ∧
      JetTest.Rates atTop (clock S.floor) S.Y.box.atHit (-1) S.width⁻¹ :=
  S.roots.rates S.Y.box.hits (Reexpansion.time _) (Floor.sharp_clock S.floor)
end Return

end Start
end Hilbert16.Insertion.Vertex.Centre
