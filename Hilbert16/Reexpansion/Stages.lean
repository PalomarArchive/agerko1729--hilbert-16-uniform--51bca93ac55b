module

public import Hilbert16.Reexpansion.TrialLimits

@[expose] public section

/-!
# Producing the two lifted stages (§8.89)

Compatibility and expansion are required only for the
fixed maps at their calibrated anchors. The numerical cost
condition uses just the new width. Field and mass visibility
are transferred to it here.
-/

noncomputable section
open Filter Function Set Topology
namespace Hilbert16.Reexpansion.Family
open Elimination Box Box.Axis
variable {B : Chart} {F : B.Scalar} {A : B.box.Axis} {m : ℕ} {S : Site B F A m}
  {D : Box} {H : Correction D} {R : Calibrated S.C H.box} {c : ℝ} {L : HitFloor}

theorem Numerical.size (h : Numerical R c) :
    Tendsto (R.width ∘ H.box.atHit) atTop (𝓝 0) := h.small.comp (tendsto_id.prodMk H.box.hy)

theorem Numerical.mass_cost (h : Numerical R c) (hv : L.Visible S.mass) :
    (L.pull R.inc.tendsto_atTop).Visible (R.width ∘ H.box.atHit) := by
  have hu : (L.pull R.inc.tendsto_atTop).Visible (fun i => R.width (H.box.atHit i)^(2*m.factorial)) := by
    refine (hv.pull R.inc.tendsto_atTop).factor (Floor.moderate_of_limit h.hits) ?_
    filter_upwards [R.unit] with i hi
    exact (div_mul_cancel₀ _ (pow_ne_zero _ hi.self_of_nhds)).symm
  exact hu.of_pow (by positivity) h.size

theorem Numerical.field_cost {v : ℝ} (h : Numerical R c) (hv : L.Visible (B.values F))
    (ht : Tendsto (R.field ∘ H.box.atHit) atTop (𝓝 v)) :
    (L.pull R.inc.tendsto_atTop).Visible (R.width ∘ H.box.atHit) := by
  have hu : (L.pull R.inc.tendsto_atTop).Visible (fun i => R.width (H.box.atHit i)^m) := by
    refine (hv.pull R.inc.tendsto_atTop).factor (Floor.moderate_of_limit ht) ?_
    exact R.atHits.mono fun _ hi => hi.trans (mul_comm _ _)
  exact hu.of_pow (by have := S.C.order; omega) h.size

abbrev output {k} (W : Scales H.box k) : Chart := ⟨H.box,k,W⟩

variable (T : Family S.C D) (P : Language) (Z : (Q : Chart) → Q.Scalar → Prop)

def Encodes : Prop :=
  ∀ q, T.L.Negligible (fun p => q p - T.init p) → ∀ᶠ n in atTop,
    ∀ (H : Correction D) (R : Calibrated S.C H.box), T.Matches n q H R → ∀ h : R.Range,
      ∃ (k : ℕ) (W : Scales H.box k), (output W).Monomial R.width ∧ B.Compatible (output W) h.change ∧
        Z (output W) R.field ∧ ∀ L : HitFloor, (L.pull R.inc.tendsto_atTop).Visible (R.width ∘ H.box.atHit) →
          P.records.holds B (output W) h.change L

variable {T P}

set_option maxHeartbeats 700000 in
theorem promotion {r w : ℕ × D.Y → ℝ} {v : ℝ}
    (h : T.Bounds) (htr : T.Trials r 0) (ht : Sample D T.floor T.height w)
    (hw : Tendsto (fun t => w t / r t) D.slices (𝓝 v)) (hv : v ≠ 0)
    (he : T.Encodes P (fun _ _ => True)) : Nonempty (P.Promotion S) := by
  obtain ⟨q,hq,hc⟩ := h.correct
  obtain ⟨n,⟨H,R,hR⟩,ha,hw,he⟩ := (hc.and ((htr.numerical hq).and
    ((htr.transverse hq ht hw).and (he q hq)))).exists
  have a := ha H R hR
  have h₁ := hw H R hR
  obtain ⟨k,W,hm,hr,_,hb⟩ := he H R hR a.range
  obtain ⟨b,_,hu⟩ := Calibrated.stable_dominant a.range hv h₁ a.mass
  have hu' : Tendsto (R.field ∘ H.box.atHit) atTop (𝓝 b) := hu.comp (tendsto_id.prodMk H.box.hy)
  exact ⟨⟨output W,R,a.range,⟨hr,fun L hL => hb L (a.field_cost hL hu')⟩,hm,v,hv,h₁,a.mass⟩⟩

theorem rescaling {E : D.Axis} {U : SectionWidth S.C E}
    (h : T.Bounds) (htr : T.Trials U.size c) (hc : 0 < c) (hu : Sample D T.floor T.numerator U.numerator)
    (he : T.Encodes P (fun Q f => Q.W.Differentiated f ∧ P.normal Q f)) :
    Nonempty (P.Rescaling S) := by
  obtain ⟨q,hq,ho⟩ := h.correct
  obtain ⟨n,⟨H,R,hR⟩,ha,ht,he⟩ := (ho.and ((htr.numerical hq).and
    ((htr.bounded hq hu).and (he q hq)))).exists
  have a := ha H R hR
  have ht' := ht H R hR
  obtain ⟨k,W,hm,hr,⟨hd,hn⟩,hb⟩ := he H R hR a.range
  obtain ⟨g,hg,_⟩ := hd.bounded ht'.bounded
  have hv : Tendsto (R.field ∘ H.box.atHit) atTop (𝓝 (g D.b)) := hg.self_of_nhds.comp H.box.hits
  exact ⟨⟨output W,R,a.range,rebase E H,ht'.reference,ht'.bounded,hd,hn,hr,fun L hL => hb L (a.mass_cost hL),
    hm,a.size,⟨c,hc,a.hits⟩,fun L hL => hb L (a.field_cost hL hv)⟩⟩

end Hilbert16.Reexpansion.Family
