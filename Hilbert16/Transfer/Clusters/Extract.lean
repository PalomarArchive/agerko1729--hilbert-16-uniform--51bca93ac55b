module

public import Hilbert16.Transfer.Clusters.Remainder

@[expose] public section

/-! The comparable-slope expansion of the actual transfer.
Coefficient functions are independent of all cutoffs. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {L : Letters I} {J : Set Y}
namespace Family
variable (F : Family L J) {y : Y}
variable {R : Rates F.A}

structure Admits (R : Rates F.A) : Prop where
  letters : L.Generators R.S
  positive : L.Positive (height 0) (2*F.A)

def component (k : List Charge) (w : List I) (p : ℂ × Y) := F.amp w p.2 * projector k p.1 (L.costs w)
def coefficient (k : List Charge) (p : ℂ × Y) := ∑' w, F.component k w p
def truncate (R : Rates F.A) (H : ℝ) (x : (ℂ × ℂ) × Y) :=
  ∑ k ∈ R.cut H, F.coefficient k (x.1.1,x.2)*kernel k x.1

namespace Admits
variable {F} (h : F.Admits R)
include h

lemma legal (w) : R.Legal (L.costs w) := Rates.legal_word h.letters h.positive w

lemma domain (hz : R.Zone c z) : (c,z) ∈ F.domain := by
  refine mem_interior_iff_mem_nhds.mpr ((R.open_zone.eventually_mem hz).mono fun p hp => ?_)
  exact ⟨_,hp.axis h.letters h.positive⟩

lemma endpoint (hz : R.Zone c z) (hy : y ∈ J) :
    AnalyticAt ℂ F.endpt ((c,z),y) ∧ ‖F.endpt ((c,z),y)‖ ≤ ∑' w, F.B.weightOf w :=
  ⟨F.analytic _ ⟨h.domain hz,hy⟩,F.norm hy (hz.axis h.letters h.positive)⟩

variable {H : ℝ} (G : R.Guard H)
include G

omit h in
lemma weighted (hy : y ∈ J) (w : List I) {C : ℝ} (hC : 0 ≤ C) {v : ℂ}
    (hv : ‖v‖ ≤ C*G.norming (Rates.order (L.costs w))) :
    ‖F.amp w y * v‖ ≤ (C*G.constant)*F.B.weightOf w := by
  have he : Rates.order (L.costs w) = w.length := by simp [Rates.order,Letters.costs]
  have hp := G.one
  rw [he] at hv
  rw [norm_mul]
  calc
    _ ≤ ‖F.amp w y‖*(C*(G.constant*(F.M^w.length/w.length.factorial))) :=
      mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_left (G.upper F.B.large _) hC)) (norm_nonneg _)
    _ = (C*G.constant)*(‖F.amp w y‖*(F.M^w.length/w.length.factorial)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (F.amp_bound hy w) (by positivity)

lemma terms (hk : k ∈ R.cut H) (hc : ‖c‖ < G.radius) (hy : y ∈ J) (w : List I) :
    AnalyticAt ℂ (F.component k w) (c,y) ∧
    ‖F.component k w (c,y)‖ ≤ ((Rates.order k).factorial * G.constant) * F.B.weightOf w := by
  obtain ⟨ha,he⟩ := G.project hc (h.legal w) hk
  exact ⟨((F.amp_hol hy w).comp_of_eq (x := (c,y)) analyticAt_snd rfl).mul (ha.comp_of_eq analyticAt_fst rfl),
    weighted G hy w (by positivity) he⟩

theorem analytic (hk : k ∈ R.cut H) : AnalyticOnNhd ℂ (F.coefficient k) (Metric.ball 0 G.radius ×ˢ J) := by
  refine AnalyticSeries.on_open (Metric.isOpen_ball.prod F.openJ)
    (F.B.summable.mul_left ((Rates.order k).factorial*G.constant)) ?_ ?_
  · exact fun w _ hp => (h.terms G hk (mem_ball_zero_iff.mp hp.1) hp.2 w).1
  exact fun w _ hp => (h.terms G hk (mem_ball_zero_iff.mp hp.1) hp.2 w).2

theorem sums (hk : k ∈ R.cut H) (hc : ‖c‖ < G.radius) (hy : y ∈ J) :
    HasSum (fun w => F.component k w (c,y)) (F.coefficient k (c,y)) :=
  ((F.B.summable.mul_left _).of_norm_bounded (fun w => (h.terms G hk hc hy w).2)).hasSum

theorem estimate (hc : ‖c‖ < G.radius) (hy : y ∈ J) (hz : R.Zone c z) :
    ‖F.endpt ((c,z),y) - F.truncate R H ((c,z),y)‖ ≤
      (G.constant*∑' w, F.B.weightOf w)*Real.exp (-H*z.re/4) := by
  have he := F.sums hy (hz.axis h.letters h.positive)
  have ha : HasSum (fun w => ∑ k ∈ R.cut H, F.component k w (c,y)*kernel k (c,z)) (F.truncate R H ((c,z),y)) :=
    hasSum_sum (fun k hk => (h.sums G hk hc hy).mul_right (kernel k (c,z)))
  have ht : HasSum (fun w => F.amp w y * residue (R.cut H) c z (L.costs w))
      (F.endpt ((c,z),y)-F.truncate R H ((c,z),y)) := by
    simpa only [residue,mul_sub,Finset.mul_sum,component,mul_assoc] using he.sub ha
  have hu (w) := weighted G hy w (Real.exp_pos _).le (G.error hz hc (h.legal w))
  exact (ht.norm_le_of_bounded (F.B.summable.hasSum.mul_left _) hu).trans_eq (by ring)

end Admits
end Family
end Hilbert16.Transfer.Cluster

