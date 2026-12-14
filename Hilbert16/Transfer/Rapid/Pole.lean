module

public import Hilbert16.Transfer.Rapid.Endpoint

@[expose] public section

/-! Principal parts and their errors can be summed with
a cost independent of the word length. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}
open scoped Classical
namespace Rapid
variable {L : Letters I} {ω : ℝ} {j i m n : ℕ}
open Residue
variable {δ B : ℝ} {N : ℕ} {u : Charge}
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {J : Set Y} {F : Family L J} {y : Y} {C d A T : ℝ} {w : List I}
namespace Scheme
variable (P : Scheme F ω)
include P

variable {s : Node} {S : Finset Node}

lemma raw_bound (h : Guard B N c u (L.costs w)) (n : ℕ) :
    ‖part u n c (L.costs w)‖ ≤ (n.factorial*B^N)*P.weight w := by
  have hh := (h.project P.toLayers (.refl _) n).2
  have hp := F.B.one_le
  have hB := h.high
  rw [weight,← mul_div_assoc,le_div_iff₀ (load_pos _)]
  calc
    _ ≤ (n.factorial*Real.exp (2*L.size w))*B^N := hh.trans (mul_le_mul_of_nonneg_left (fee_upper h.high) (by positivity))
    _ = (n.factorial*B^N)*Real.exp (2*L.size w) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ hp)) (by positivity)

lemma weighted (hy : y ∈ J) (hc : 0 ≤ C) {u : ℂ} (hh : ‖u‖ ≤ C*P.weight w) :
    ‖F.amp w y*u‖ ≤ C*F.B.weightOf w := by
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (P.amp hy _) hc

lemma pole_term (hy : y ∈ J) (h : Guard B N c s.1 (L.costs w)) :
    AnalyticAt ℂ (F.poleTerm s w) (c,y) ∧ ‖F.poleTerm s w (c,y)‖ ≤ (s.2.factorial*B^N)*F.B.weightOf w := by
  have ha := (h.project P.toLayers (.refl _) s.2).1
  have hb := h.high
  exact ⟨((F.amp_hol hy w).comp_of_eq (x := (c,y)) analyticAt_snd rfl).mul (ha.comp_of_eq analyticAt_fst rfl),
    P.weighted hy (by positivity) (P.raw_bound h _)⟩

lemma pole_sum (hy : y ∈ J) (h : ∀ w, Guard B N c s.1 (L.costs w)) :
    HasSum (fun w => F.poleTerm s w (c,y)) (F.pole s (c,y)) :=
  ((F.B.summable.mul_left _).of_norm_bounded (fun w => (P.pole_term hy (h w)).2)).hasSum

lemma pole_hol (hy : y ∈ J) (h : ∀ᶠ d in 𝓝 c, ∀ w, Guard B N d s.1 (L.costs w)) :
    AnalyticAt ℂ (F.pole s) (c,y) := by
  obtain ⟨D,hD,ho,hc⟩ := mem_nhds_iff.mp h
  exact AnalyticSeries.on_open (ho.prod F.openJ) (F.B.summable.mul_left _)
    (fun w _ hp => (P.pole_term hp.2 (hD hp.1 w)).1) (fun w _ hp => (P.pole_term hp.2 (hD hp.1 w)).2) _ ⟨hc,hy⟩

theorem residue_estimate (hy : y ∈ J) (hz : Zone F.A T c z) (hc : c.im ≠ 0) (hb : 1 ≤ B)
    (hp : ∀ s ∈ S, ∀ w, Guard B N c s.1 (L.costs w))
    (ha : ∀ s w, (basis s).Subperm (L.costs w) → total s.1 c z < d → s ∈ S) :
    ‖F.endpt ((c,z),y)-F.keep S ((c,z),y)‖ ≤ (B^N*∑' w,F.B.weightOf w)*Real.exp (-d/2) := by
  have he := P.sums hz hy
  have hg : HasSum (fun w => ∑ s ∈ S, F.poleTerm s w (c,y)*kernel (basis s) (c,z)) (F.keep S ((c,z),y)) :=
    hasSum_sum (fun s hs => (P.pole_sum hy (hp _ hs)).mul_right (kernel (basis s) (c,z)))
  have hh : HasSum (fun w => F.amp w y * error S c z (L.costs w)) (F.endpt ((c,z),y)-F.keep S ((c,z),y)) := by
    simpa only [error,mul_sub,Finset.mul_sum,Family.poleTerm,Residue.term,mul_assoc] using he.sub hg
  have hu (w : List I) : ‖F.amp w y*error S c z (L.costs w)‖ ≤ (Real.exp (-d/2)*B^N)*F.B.weightOf w := by
    have hM := F.B.mpos
    have hv : Selection B N S c z d (Real.exp (-d/2)*(F.M^w.length*Real.exp (2*L.size w))) (L.costs w) :=
      ⟨by positivity,hb,fun _ h => hp _ h _,fun s => ha s w,fun _ => P.decay hz⟩
    refine P.weighted hy (by positivity) ?_
    rw [weight,← mul_div_assoc,le_div_iff₀ (load_pos _)]
    exact ((hv.error_bound hc).trans (mul_le_mul_of_nonneg_left (fee_upper hb) hv.pos)).trans_eq (by ring)
  exact (hh.norm_le_of_bounded (F.B.summable.hasSum.mul_left _) hu).trans_eq (by ring)

end Scheme
end Rapid
end Hilbert16.Transfer.Cluster
