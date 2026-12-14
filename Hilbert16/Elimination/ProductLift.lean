module

public import Hilbert16.Elimination.LiftWidth

@[expose] public section

/-!
# Product lifts and corrections of a bounded lift

A product lift is sufficient when the lower-dimensional map
and its width can be used literally. A perturbed lift can
use the same reference section, independently of the map
used to solve for the corrected hits.
-/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination.Box.Axis.CentreImage
variable {B D : Box} {F : B.Scalar} {A : B.Axis} {m : ℕ} {C : A.Contacts F m}
  (R : CentreImage C D)

structure LocalChart : Prop where
  cont : ∀ᶠ i in atTop, ContinuousAt R.forward (D.atHit i) ∧ ContinuousAt R.width (D.atHit i)
  unique : ∀ᶠ i in atTop, ∀ᶠ w in 𝓝 (D.atHit i), R.forward w = R.forward (D.atHit i) → w = D.atHit i

namespace BoundedLift
variable {R} (V : R.BoundedLift)

theorem continuous_param : Continuous V.param := continuous_fst.prodMk (continuous_fst.comp continuous_snd)

def product (h : R.LocalChart) : Calibrated C V.box where
  σ := R.σ ∘ V.φ
  inc := R.inc.comp V.inc
  forward := V.forward
  width := V.width
  hit := V.hits
  continuous := by
    filter_upwards [V.inc.tendsto_atTop.eventually h.cont] with i hi
    exact (hi.1.comp (f := V.param) (x := V.box.atHit i) V.continuous_param.continuousAt).prodMk
      ((hi.2.comp (f := V.param) (x := V.box.atHit i) V.continuous_param.continuousAt).mul (continuous_snd.comp continuous_snd).continuousAt)
  unit := Eventually.of_forall fun _ => Eventually.of_forall fun q => (R.width_pos (V.param q)).ne'
  unique := by
    filter_upwards [V.inc.tendsto_atTop.eventually h.unique] with i hi
    filter_upwards [(V.continuous_param.tendsto (V.box.atHit i)).eventually hi] with q hq he
    have hq' : V.param q = V.param (V.box.atHit i) := hq (congrArg Prod.fst he)
    have he' : R.width (V.param q) * q.2.2 = R.width (V.param (V.box.atHit i)) * (V.box.atHit i).2.2 :=
      congrArg Prod.snd he
    rw [hq'] at he'
    obtain ⟨hx,hy⟩ := Prod.mk.inj hq'
    exact Prod.ext hx (Prod.ext hy (mul_left_cancel₀ (R.width_pos _).ne' he'))

theorem accurate (h : R.LocalChart) : V.reference.Accurate (V.product h) := by
  have he (q : ℕ × V.box.Y) : V.reference.size q = V.width (V.box.slice q) := by
    simp only [SectionWidth.size,horizontal,coords,reference,comp_apply]
    rfl
  have hf (q : ℕ × V.box.Y) : V.reference.numerator q = F ((V.product h).project (V.box.slice q)) := by
    rw [SectionWidth.numerator,he]
    simp only [height,horizontal,coords,reference,comp_apply]
    rfl
  constructor
  · refine Eventually.of_forall fun y => tendsto_const_nhds.congr' (Eventually.of_forall fun q => ?_)
    dsimp only
    rw [he]
    exact (div_self (R.width_pos _).ne').symm
  refine Eventually.of_forall fun y => tendsto_const_nhds.congr' (Eventually.of_forall fun q => ?_)
  dsimp only
  rw [hf,sub_self,zero_div]

abbrev corrected (H : Correction V.box) : H.box.Axis :=
  ⟨D.Y,ContinuousLinearEquiv.refl ℝ _,0⟩

def before (H : Correction V.box) : SectionWidth C (V.corrected H) where
  param := V.reference.param
  width := V.reference.width
  lower := V.reference.lower
  upper := V.reference.upper
  positive := V.reference.positive
  large := V.reference.large
  small := V.reference.small
  mass := V.reference.mass

variable {N : (D : Box) → D.Scalar → Prop}

theorem rescale_product (hd : D.dim ≤ A.rest.dim) (h : R.LocalChart) {n : ℕ} {W : Scales V.box n}
    (hw : W.Differentiated (V.product h).field) (hn : N V.box (V.product h).field) : Rescales N C :=
  rescales_of_slice (V.dim hd) (V.accurate h) hw hn

theorem rescale (hd : D.dim ≤ A.rest.dim) (M : Approximate C V.box)
    (h : ∀ (H : Correction V.box) (hc : M.Calibrates H),
      ∃ (n : ℕ) (W : Scales H.box n), (V.before H).Accurate (M.lift hc) ∧
        W.Differentiated (M.lift hc).field ∧ N H.box (M.lift hc).field) :
    Rescales N C :=
  rescales_of_approximate M (V.dim hd) fun H hc => ⟨_,_,h H hc⟩

end BoundedLift
end Hilbert16.Elimination.Box.Axis.CentreImage
