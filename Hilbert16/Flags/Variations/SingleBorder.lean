module

public import Hilbert16.Flags.OutwardSamples
public import Hilbert16.Flags.Segment.Universal

@[expose] public section

/-! A border under a single family of independent samples has
uniform cutoff constants. The family may itself include any
number of paths with common geometric parameters. -/

noncomputable section
open Filter Function Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response TrialSegment Spectrum Implicit
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {y : ι→ℝ} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {side : Bool}
local notation "Y" => (ι→ℂ)
local notation "X" => Point n (ι→ℂ)
local notation "ℬ" => L.sampleBorder y bg i side

attribute [local irreducible] sampleBorder
variable (L y bg i side)
def SingleBorder (e : Filter X) : Prop :=
  ∃ (β : Type) (m : Filter β) (d : ℕ) (B C p : ℝ)
    (P : L.TargetFamily m B («Y»:=ι→ℂ)) (Q : β → Gaussian.Request ι d),
    P.TargetJets bg Q ∧ Gaussian.Request.Receding Q y C m ∧ 2 ≤ p ∧ e ≤ map P.point (P.border p i side)

variable {L y bg i side} {e e' : Filter (Point n (ι→ℂ))} {B C p : ℝ} {d : ℕ}
  {P : L.TargetFamily m B («Y»:=ι→ℂ)} {Q : β → Gaussian.Request ι d}

theorem TargetFamily.TargetJets.single (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
    (hp : 2 ≤ p) (i : Fin (n+1)) (side : Bool) :
    L.SingleBorder y bg i side (map P.point (P.border p i side)) :=
  ⟨β,m,d,B,C,p,P,Q,h,ht,hp,le_rfl⟩

theorem SingleBorder.mono (h : L.SingleBorder y bg i side e) (he : e' ≤ e) : L.SingleBorder y bg i side e' := by
  obtain ⟨β,m,d,B,C,p,P,Q,h,ht,hp,hv⟩ := h
  exact ⟨β,m,d,B,C,p,P,Q,h,ht,hp,he.trans hv⟩

theorem SingleBorder.le (h : L.SingleBorder y bg i side e) : e ≤ ℬ := by
  obtain ⟨β,m,d,B,C,p,P,Q,h,ht,hp,hv⟩ := h
  exact hv.trans (h.arrives_border ht hp i side)

variable (L y bg)
def commonRim (B : ℝ) (i : Fin (n+1)) (p : ℝ) : Filter X :=
  let P := TargetFamily.allScenes L B y bg
  map P.point (P.rim i p)

theorem commonRim_single (B : ℝ) (i : Fin (n+1)) (p : ℝ) (hp : 2 ≤ p) : L.SingleBorder y bg i true (L.commonRim y bg B i p) :=
  (TargetFamily.allScenes_jets L B y bg).single (TargetFamily.allScenes_recedes L B y bg) hp i true

variable {L y bg} {H : Type}

namespace Outward
variable (S : L.Outward bg y H) (Q : L.Register bg y)

def testing : L.Register bg y where
  active := Q.active
  edge k := {j | j ∈ (S.register Q).edge k ∧ ∃ i : Fin (n+1),i.val=k ∧ ∃ side,L.SingleBorder y bg i side (map j.before j.l)}

lemma testing_fewer : (S.testing Q).Fewer (S.register Q) :=
  ⟨fun _ _ h => h,fun _ _ h => h.1⟩

def commonBand (B : ℝ) (i : Fin (n+1)) (p : ℝ) :=
  S.pool i ⊓ comap TracePoint.before (L.commonRim y bg B i p)

def commonJoint (B : ℝ) (i : Fin (n+1)) (p : ℝ) : Junction n Y :=
  ⟨_,S.commonBand B i p,TracePhase i,(S.rises i).mono_left inf_le_left,TracePoint.before,TracePoint.after⟩

theorem registered_common (B : ℝ) (i : Fin (n+1)) (hp : 2 ≤ p) :
    S.commonJoint B i p ∈ (S.testing Q).edge i.val := by
  have hc := L.commonRim_single y bg B i p hp
  have hs : S.commonBand B i p ≤ S.band i := inf_le_inf_left _ (comap_mono hc.le)
  exact ⟨.inr ⟨i,rfl,.rfl,TracePoint.tag,tendsto_id.mono_left hs⟩,i,rfl,true,hc.mono (map_le_iff_le_comap.mpr inf_le_right)⟩

variable {S Q} {R : L.Outward bg y H} {Q' : L.Register bg y}
lemma testing_mono (hr : ∀ i,R.pool i ≤ S.pool i) (hQ : Q'.Fewer Q) :
    (R.testing Q').Fewer (S.testing Q) :=
  ⟨hQ.1,fun _ _ h => ⟨(fewer hr hQ).2 _ h.1,h.2⟩⟩

variable (S : Set (Deck.SampleSet L bg y)) (E : Set (TestPath.FixedSet L bg y)) [l.NeBot]
def single := (mixed S E).testing (Deck.SampleSet.register S (TestPath.FixedSet.register E))
theorem single_fewer : (single S E).Fewer (mixedRegister S E) := testing_fewer ..

variable {S E} {S' : Set (Deck.SampleSet L bg y)} {E' : Set (TestPath.FixedSet L bg y)}
theorem single_mono (hs : S' ⊆ S) (he : E' ⊆ E) : (single S' E').Fewer (single S E) := by
  have h : ∀ i,samples S' E' i ⊆ samples S E i := by
    rintro i e (⟨P,hp,h⟩|⟨P,hp,h⟩)
    · exact .inl ⟨P,hs hp,h⟩
    exact .inr ⟨P,he hp,h⟩
  exact testing_mono (S:=mixed S E) (R:=mixed S' E') (collect_mono L bg y (samples S E) h)
    (Deck.SampleSet.fewer hs (TestPath.FixedSet.fewer he))

end Outward
end Hilbert16.Flags.Layout





