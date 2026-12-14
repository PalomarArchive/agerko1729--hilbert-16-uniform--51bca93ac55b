module

public import Hilbert16.Interior.ContourProfiles

@[expose] public section

/-! # Holomorphic dependence of the segment profiles, clocks and speeds -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] {x : X}
    {t : X → ℂ} (ht : AnalyticAt ℂ t x) {e : Bool} {C : ℝ}
    {v : X → Site} {p : X → Segment} (hv : AnalyticAt ℂ v x) (hp : AnalyticAt ℂ p x)

include ht in
theorem analytic_side (up : Bool) : AnalyticAt ℂ (fun y => side up (t y)) x := by
  cases up
  · exact analyticAt_const.sub ht
  exact ht

include hv in
theorem analytic_piece (i : Leg) (h : Admissible e C (v x)) : AnalyticAt ℂ (fun y => piece C (v y) i) x := by
  have hl : AnalyticAt ℂ (fun y => L (v y)) x := analyticAt_fst.comp (analyticAt_snd.comp hv)
  have hd : AnalyticAt ℂ (fun y => pivot C (v y)) x :=
    analyticAt_const.mul ((analyticAt_clog (.inl h.length_pos)).comp_of_eq hl rfl)
  have hm : AnalyticAt ℂ (fun y => strip C (v y)) x := hl.sub (hd.add hd)
  cases i
  · exact analyticAt_const.prod (hd.prod (hm.add hd))
  · exact hd.prod (hm.prod hd)
  exact (hd.add hm).prod (hd.prod analyticAt_const)

include hv in
theorem analytic_anchor (left : Bool) : AnalyticAt ℂ (fun y => anchor (v y) left) x := by
  cases left
  · exact (analyticAt_fst.comp hv).add (analyticAt_fst.comp (analyticAt_snd.comp hv))
  exact analyticAt_fst.comp hv

include ht hp in
theorem analytic_dist (left : Bool) : AnalyticAt ℂ (fun y => distTo (p y) left (t y)) x := by
  have he := (analytic_side ht left).mul (analyticAt_fst.comp (analyticAt_snd.comp hp))
  cases left
  · exact (analyticAt_snd.comp (analyticAt_snd.comp hp)).add he
  exact (analyticAt_fst.comp hp).add he

include ht hv hp
theorem analytic_clock : AnalyticAt ℂ (fun y => clock (v y) (p y) (t y)) x :=
  (analyticAt_fst.comp hv).add (analytic_dist ht hp true)

variable (h : Route e (v x) (p x)) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (he : t x = s)
include h hs he

theorem analytic_power (left : Bool) (b : ℝ) :
    AnalyticAt ℂ (fun y => power (v y) left b (clock (v y) (p y) (t y))) x := by
  have hk : Node (q (v x)) (δ (v x)) (clock (v x) (p x) (t x)) := by rw [he]; exact h.node hs
  have ha := analytic_clock ht hv hp
  have hd := ((analyticAt_clog hk.inside).comp_of_eq ha rfl).sub
    ((analyticAt_clog (.inl (h.atAnchor left).2)).comp_of_eq (analytic_anchor hv left) rfl)
  have hu := analytic_offset (analyticAt_fst.comp hv) (analyticAt_snd.comp (analyticAt_snd.comp hv)) ha hk
  exact (analyticAt_const.mul (hd.add hu)).cexp

theorem analytic_charges :
    AnalyticAt ℂ (fun y => chargeG (v y) (p y) (t y)) x ∧ AnalyticAt ℂ (fun y => chargeH (v y) (p y) (t y)) x := by
  have hk : Node (q (v x)) (δ (v x)) (clock (v x) (p x) (t x)) := by rw [he]; exact h.node hs
  have ha := analytic_clock ht hv hp
  have hq := analyticAt_fst.comp hv
  have hd := analyticAt_snd.comp (analyticAt_snd.comp hv)
  have hu := analytic_loc hq hd ha hk
  have hb := analytic_denom hq hd ha hk
  have hm := analyticAt_fst.comp (analyticAt_snd.comp hp)
  exact ⟨hm.div hb hk.nonzero,hm.mul (hu.div hb hk.nonzero)⟩

variable {n : ℕ} (E : Profile n) {a : X → Amps n} (ha : AnalyticAt ℂ a x)
include ha

theorem analytic_slow (up : Bool) :
    AnalyticAt ℂ (fun y => slow E up (v y) (a y) (clock (v y) (p y) (t y))) x :=
  analyticAt_pi_iff.mpr fun i => (analyticAt_pi_iff.mp ha i).mul (analytic_power ht hv hp h hs he _ _)

theorem analytic_fast (β : Amplitudes n) :
    AnalyticAt ℂ (fun y => fast E β (v y) (p y) (a y) (t y)) x :=
  analyticAt_pi_iff.mpr fun i => (analyticAt_pi_iff.mp ha i).mul
    ((analyticAt_const.mul (analytic_dist ht hp (E.endAt i))).cexp.mul (analytic_power ht hv hp h hs he _ _))

end Hilbert16.Interior.Contour
