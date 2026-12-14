module

public import Hilbert16.Flags.IndependentTargets
public import Hilbert16.Flags.TrialTaylor
public import Hilbert16.Flags.TerminalProbe

@[expose] public section

/-! The analytic terminal input varies on a fixed neighbourhood of the real line. -/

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

open DiscEstimate Metric CauchyGreen

def Pilot (G : β × ℂ → ℂ) (c : ℂ) :=
  ∃ r ∈ Ioc (0:ℝ) 1,∀ ε > 0,∀ᶠ x in T.points 0 (T.zone 0),
    ∀ w ∈ closedBall (x.2.re:ℂ) r,AnalyticAt ℂ (sectionAt x.1 G) w ∧ ‖G (x.1,w)-c‖ ≤ ε

lemma place_ball {r : ℝ} (hr : 0 < r) : ∀ᶠ x in T.points 0 (T.zone 0),x.2 ∈ closedBall (x.2.re:ℂ) r := by
  filter_upwards [T.narrow_strip hr 0 0] with x hx
  rwa [mem_closedBall,dist_eq_norm,vertical_norm]

variable {T} {c : ℂ}

lemma Pilot.regular (h : T.Pilot G c) : T.Regular 0 0 (T.zone 0) (-G) := by
  obtain ⟨r,hr,hd⟩ := h
  have hg : ∀ᶠ x in T.points 0 (T.zone 0),AnalyticAt ℂ (sectionAt x.1 (-G)) x.2 ∧
      ‖(-G) x‖ ≤ 1+‖c‖ := by
    filter_upwards [hd 1 one_pos,T.place_ball hr.1] with x hd hx
    obtain ⟨ha,hb⟩ := hd _ hx
    refine ⟨ha.neg,?_⟩
    rw [Pi.neg_apply,norm_neg]
    linarith [norm_sub_norm_le (G x) c]
  exact .of_hol (hg.mono fun _ h => h.1) (.bounded (hg.mono fun _ h => h.2))

lemma Pilot.tiny (h : T.Pilot G c) (N : ℕ) (he : 0 < ε) :
    ∀ᶠ x in T.points 0 (T.zone 0),AnalyticAt ℂ (sectionAt x.1 G) (x.2.re:ℂ) ∧
      TinyJet (sectionAt x.1 (G - fun _ => c)) N ε x.2 := by
  obtain ⟨r,hr,hd⟩ := h
  have hb := pow_pos (zero_lt_one.trans_le (cost_one hr.1 hr.2)) N
  filter_upwards [hd _ (div_pos he hb),T.place_ball hr.1] with x hd hx
  have ha := (hd _ (mem_closedBall_self hr.1.le)).1
  refine ⟨ha,tiny_disc hr.1 hr.2 he.le (ha.sub analyticAt_const) ?_ ((le_div_iff₀' hb).mp (hd _ hx).2)⟩
  intro w hw
  have ht : AnalyticAt ℂ (sectionAt x.1 (G - fun _ => c)) w := (hd w hw).1.sub analyticAt_const
  refine ⟨ht.restrictScalars.contDiffAt,(le_div_iff₀' hb).mp (hd w hw).2,?_⟩
  rw [dbar_eq_zero ht.differentiableAt,norm_zero,mul_zero]
  positivity

lemma Pilot.subtract [m.NeBot] (h : T.Pilot F c) (hg : T.Regular 0 k (T.zone 0) G)
    (ht : T.ThinDefect k (T.zone 0) G) :
    T.Regular 0 k (T.zone 0) (G-F) ∧ T.ThinDefect k (T.zone 0) (G-F) := by
  have hl := T.later (O:=T.zone 0) (Nat.zero_le k)
  rw [sub_eq_add_neg]
  refine ⟨hg.add (h.regular.restrict hl) ((T.re_large _ _).eventually_ge_atTop 0),fun N => ?_⟩
  obtain ⟨r,hr,hd⟩ := h
  filter_upwards [hg.smooth,ht N,(hd 1 one_pos).filter_mono hl,(T.place_ball hr.1).filter_mono hl] with x hg ht hd hx
  have ha := (hd _ hx).1.neg.differentiableAt
  change ‖dbar (fun v => sectionAt x.1 G v + (-sectionAt x.1 F) v) x.2‖ ≤ _
  rw [dbar_add (hg.differentiableAt one_ne_zero) (ha.restrictScalars ℝ),dbar_eq_zero ha,add_zero]
  exact ht

end Hilbert16.Flags.Layout.Moving


