module

public import Hilbert16.Transfer.Rapid.Scheme

@[expose] public section

/-! Absolute convergence of the complex transport endpoint
and uniform kernel estimates on the rapid domain. -/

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

variable (hz : Zone F.A T c z)
include hz

lemma total_pos (w : List I) (ha : a ∈ L.costs w) : 0 ≤ total a c z := by
  rw [total_expand]
  obtain ⟨h₁,h₂⟩ := P.toLayers.positive _ ha
  exact add_nonneg (mul_nonneg h₁ (hz.1.trans hz.2.2.1).le) (mul_nonneg h₂ hz.2.2.2.1.le)

lemma decay (hl : l.Subperm (L.costs w)) (hd : ∀ a ∈ l, d ≤ total a c z) :
    ‖kernel l (c,z)‖*load l ≤ Real.exp (-d/2)*(F.M^w.length*Real.exp (2*L.size w)) := by
  obtain ⟨V,hv⟩ := hz.cone P.toLayers P.large F.B.pos w
  have hp := F.B.mpos
  cases l with
  | nil => simp [kernel]; positivity
  | cons a k =>
    have ht := (hv.restrict hl).factorial hd
    have hu := P.toLayers.factorial hl (rfl : (a::k).length=k.length+1)
    have hm : k.length ≤ w.length := by simpa [Letters.costs] using hl.length_le
    have hg := (pow_le_pow_left₀ (margin_pos _).le F.B.large k.length).trans
      (pow_le_pow_right₀ F.B.one_le hm)
    have hk := margin_pos F.A
    refine (mul_le_mul ht hu (load_pos _).le (by positivity)).trans ?_
    rw [← mul_assoc,div_mul_cancel₀ _ (by positivity),mul_assoc]
    gcongr

lemma term (hy : y ∈ J) (w : List I) : ‖F.amp w y*kernel (L.costs w) (c,z)‖ ≤ F.B.weightOf w := by
  have hd := P.decay hz (.refl (L.costs w)) (fun a ha => P.total_pos hz w ha)
  rw [neg_zero,zero_div,Real.exp_zero,one_mul,← le_div_iff₀ (load_pos _)] at hd
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left hd (norm_nonneg _)).trans (P.amp hy w)

lemma sums (hy : y ∈ J) :
    HasSum (fun w => F.amp w y * kernel (L.costs w) (c,z)) (F.endpt ((c,z),y)) := by
  rw [F.eq_sum]
  exact (F.B.summable.of_norm_bounded (P.term hz hy)).hasSum

theorem endpoint (hy : y ∈ J) :
    AnalyticAt ℂ F.endpt ((c,z),y) ∧ ‖F.endpt ((c,z),y)‖ ≤ ∑' w,F.B.weightOf w := by
  refine ⟨?_,(P.sums hz hy).norm_le_of_bounded F.B.summable.hasSum (P.term hz hy)⟩
  rw [show F.endpt = fun x => ∑' w,F.amp w x.2*kernel (L.costs w) x.1 from funext F.eq_sum]
  exact AnalyticSeries.on_open ((open_zone F.A T).prod F.openJ) F.B.summable
    (fun w x hx => ((F.amp_hol hx.2 w).comp analyticAt_snd).mul ((entire _ _).comp analyticAt_fst))
    (fun w x hx => P.term hx.1 hx.2 w) _ ⟨hz,hy⟩

end Scheme
end Rapid
end Hilbert16.Transfer.Cluster
