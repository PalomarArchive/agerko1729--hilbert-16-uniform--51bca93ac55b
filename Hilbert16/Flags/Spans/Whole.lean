module

public import Hilbert16.Flags.Spans.Extension

@[expose] public section

/-! Taylor control on cores and moving flanks of each uncharged tier. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Gluing Transfer
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k d : ℕ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
  {q : ℕ} {Y : Type} {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
  (W : Fin (n+1) → β × ℂ → ℂ) (X : ℕ → β × ℂ → Point n Y)
  {V : Point n Y → ℂ} {S : Support} {H : ℝ → Tree n Y q} {D : Tree n Y q} {b : q ≤ n+1} {hq : q+1 ≤ n+1}

open DiscEstimate
variable {T W} {P : β × ℂ → ℂ} {c : ℂ} [m.NeBot]
  (hw : T.Weights W) (he : T.Selections W R) (hP : T.Pilot P c)
include hw he hP

lemma ZeroLine.base_tiny (hl : T.ZeroLine W R P 0 w d)
    (hg : T.Passable R 0 k w G) (hd : T.ThinDefect k (T.zone 0) G)
    (hs : T.Shadows k 0 G (raw R w)) (N : ℕ) (hε : 0 < ε) :
    ∀ᶠ x in T.points (k+d+1) (T.zone 0),Traced (G-P) N ε x := by
  have ha := hl.decay hs
  cases hl with
  | step _ _ _ hi => exact (hi rfl).elim
  | base w I hb hu hpilot =>
    obtain ⟨hr,ht⟩ := hP.subtract hg.regular hd
    have hc := hg.base_collar hw he hb hpilot
    have hz : k ≤ k+3*I.card := Nat.le_add_right _ _
    have hf := decay_same ha (EventuallyEq.rfl.sub
      (hpilot.filter_mono ((T.flank_le _ _).trans (T.later (Nat.zero_le _)))))
    rw [show k+(3*I.card+1)+1=k+3*I.card+2 by omega]
    exact (hr.restrict (T.later hz)).base_trace hc (ht.restrict (T.later hz)) (decay_flank_later hf hz) N hε

theorem ZeroLine.whole (hl : T.ZeroLine W R P i w d)
    (hg : T.Passable R i k w G) (hd : T.ThinDefect k (T.zone i) G)
    (hs : T.Shadows k i G (raw R w)) (N : ℕ) (hε : 0 < ε) :
    ∀ᶠ x in T.points (k+d+1) (T.zone i),Traced (G-P) N ε x := by
  by_cases hi : i = 0
  · subst i
    exact hl.base_tiny hw he hP hg hd hs N hε
  refine T.flank_join ?_ fun δ hδ => ?_
  · obtain ⟨F,v,hv,hF,_,heq⟩ := hl.outer hw he hP hg hd hi ⟨one_pos,le_rfl⟩
    have hG := decay_flank_height (decay_flank_later (hl.decay hs) (show k ≤ k+d+1 by omega)) N (half_pos hε)
    filter_upwards [(hF.higher hv hi N hε).filter_mono (T.flank_le _ _),
      heq.filter_mono (T.flank_later _ (Nat.le_succ _)),hG] with x hF heq hG
    apply hF
    change ‖G x-P x-(F x-P x)‖ ≤ _
    rw [sub_sub_sub_cancel_right,heq]
    exact hG
  obtain ⟨F,v,hv,hF,heq,_⟩ := hl.outer hw he hP hg hd hi hδ
  filter_upwards [(hF.higher hv hi N hε).filter_mono (T.core_zone _ _ hδ),
    heq.filter_mono (T.later (Nat.le_succ _))] with x hF heq
  apply hF
  change ‖G x-P x-(F x-P x)‖ ≤ _
  rw [heq,sub_self,norm_zero]
  positivity

lemma ZeroLine.trace_here (hl : T.ZeroLine W R P i w d)
    (hg : T.Passable R i k w G) (hd : T.ThinDefect k (T.zone i) G)
    (hs : T.Shadows k i G (raw R w)) :
    T.TraceTo (k+d+1) i (G - fun _ => c) (raw R w - fun _ => c) := by
  filter_upwards [hs] with δ hx N ε hε
  have hu := T.active_zone i δ (k+d+1)
  have hv := hu.trans ((T.zone_le (Fin.zero_le i) _).trans (T.later (Nat.zero_le _)))
  filter_upwards [(hl.whole hw he hP hg hd hs N (half_pos hε)).filter_mono hu,
    (hP.tiny N (half_pos hε)).filter_mono hv,hx.filter_mono (T.later (by omega))] with x hu hv hx ha
  have his : sectionAt x.1 (G-P) + sectionAt x.1 (P - fun _ => c) = sectionAt x.1 (G - fun _ => c) :=
    funext fun _ => sub_add_sub_cancel ..
  have ha' : AnalyticAt ℂ (sectionAt x.1 (G-P)) (x.2.re:ℂ) := by
    rw [← his] at ha
    simpa only [add_sub_cancel_right] using ha.sub hv.2.analytic
  have hr := (hu ha').add hv.2
  rw [his,add_halves] at hr
  exact hr.span.congr .rfl (congrArg (· - c) hx)

end Hilbert16.Flags.Layout.Moving
