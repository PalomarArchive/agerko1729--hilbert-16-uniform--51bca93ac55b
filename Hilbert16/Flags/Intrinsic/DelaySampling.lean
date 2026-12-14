module

public import Hilbert16.Flags.IndividualProfile
public import Hilbert16.Flags.TraversalDelay

@[expose] public section

/-! A finite delay of a common moving probe preserves
its geometric and differential constraints. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Complexify Transfer
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
  {A B U p : ℝ} {drift : Option ℝ} {T : L.Moving m A B U p drift}
  {i : Fin (n+1)} {X : β × ℂ → Point n (ι→ℂ)} {Z : ℕ → β × ℂ → Point n (ι→ℂ)}
  {R : Fin (n+1) → β × ℂ → Point n (ι→ℂ)} {W : Fin (n+1) → β × ℂ → ℂ}

theorem MasterTrial.delay (h : T.MasterTrial y bg i X) (d : ℕ) : (T.delay d).MasterTrial y bg i X := by
  obtain ⟨P,Q,hP,⟨a,S,C,hS,hr⟩,⟨b,V,D,hb,hV,ht⟩,⟨k,hk,hu⟩,hx⟩ := h
  have hv : Tendsto id ((T.delay d).points 0 ((T.delay d).zone i)) (T.points 0 (T.zone i)) :=
    tendsto_id.mono_left (T.delay_le d _ _)
  have hQ {P : L.TargetFamily (T.points 0 (T.zone i)) B (Y:=ι→ℂ)}
      {a : ℕ} {S : β × ℂ → Gaussian.Request ι a} (h : P.TargetJets bg S) : (P.reindex hv).TargetJets bg S :=
    ⟨h.pos,hv.eventually h.place,hv.eventually h.target,(hv.eventually h.reach).mono fun _ ⟨a,b,c⟩ => ⟨a,b,c⟩⟩
  have hm {a : ℕ} {S : β × ℂ → Gaussian.Request ι a} {C : ℝ}
      (h : Gaussian.Request.Receding S y C (T.points 0 (T.zone i))) :
      Gaussian.Request.Receding S y C ((T.delay d).points 0 ((T.delay d).zone i)) :=
    ⟨h.value.comp hv,h.jets.comp hv,h.height.comp hv,hv.eventually h.accurate⟩
  exact ⟨P.reindex hv,Q.reindex hv,hv.eventually hP,⟨a,S,C,hQ hS,hm hr⟩,
    ⟨b,V,D,hb,hQ hV,hm ht⟩,⟨k,hk,hu.reindex hv⟩,hv.eventually hx⟩

omit [Fintype ι] in
theorem Restores.delay (h : T.Restores bg i X) (d : ℕ) : (T.delay d).Restores bg i X := by
  have hv := T.delay_le d 0 (T.zone i)
  refine ⟨h.expression.filter_mono hv,fun k => (h.smooth k).filter_mono hv,fun k => ?_,fun k => ?_,h.cover.filter_mono hv⟩
  · obtain ⟨C,hC⟩ := h.bound k
    exact ⟨C,hC.filter_mono hv⟩
  obtain ⟨ε,he,r,hr,hC⟩ := h.defect k
  exact ⟨ε,he,r,hr,hC.filter_mono hv⟩

theorem ProfileTest.delay (h : T.ProfileTest bg y W Z R) (d : ℕ) :
    (T.delay d).ProfileTest bg y W Z R :=
  ⟨fun i => (h.trial i).delay d,fun i j hj => (h.track i j hj).mono_left (T.delay_le d _ _),
    fun i => (h.restore i).delay d,fun i => (h.read i).mono fun _ hg => hg.filter_mono (T.delay_le d _ _),
    h.weight.delay d,h.side.delay d,h.similar.delay d⟩

end Hilbert16.Flags.Layout.Moving
