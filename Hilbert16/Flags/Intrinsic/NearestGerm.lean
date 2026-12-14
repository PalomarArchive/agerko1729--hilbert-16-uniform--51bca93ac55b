module

public import Hilbert16.Flags.NearestZero
public import Mathlib.Analysis.Calculus.ImplicitContDiff

@[expose] public section

/-! Analytic germs selected by nearest roots. The reference
function need only be continuous at a root on the seam. -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.ImplicitJet
variable {K E : Type} [RCLike K] [NormedAddCommGroup E] [NormedSpace K E] [CompleteSpace E]
  {f : E × K → K} {q : E} {t : K} {g p : E → K}

structure Branch (f : E × K → K) (q : E) (t : K) (g : E → K) : Prop where
  analytic : AnalyticAt K g q
  value : g q = t
  unique : ∀ᶠ w in 𝓝 (q,t),f w = 0 ↔ g w.1 = w.2

def chooseRoot (f : E × K → K) (p : E → K) (q : E) :=
  p q + nearestZero (fun s => f (q,p q + s))

lemma regular (ha : AnalyticAt K f (q,t)) (hz : f (q,t) = 0)
    (hd : deriv (fun s => f (q,s)) t ≠ 0) : ∃ g,Branch f q t g := by
  have hi : ((fderiv K f (q,t)).comp (ContinuousLinearMap.inr K E K)).IsInvertible := by
    rw [← (ha.differentiableAt.hasFDerivAt.comp t (hasFDerivAt_prodMk_right q t)).fderiv]
    exact ⟨ContinuousLinearEquiv.unitsEquivAut K (Units.mk0 _ hd),by
      ext
      change (1:K) * deriv (fun s => f (q,s)) t = _
      rw [one_mul];rfl⟩
  have hc : ContDiffAt K ⊤ f (q,t) := ha.contDiffAt
  refine ⟨hc.implicitFunction top_ne_bot hi,(hc.contDiffAt_implicitFunction top_ne_bot hi).analyticAt,
    hc.implicitFunction_apply_self top_ne_bot hi,?_⟩
  have he := hc.eventually_apply_eq_iff_implicitFunction top_ne_bot hi
  rwa [hz] at he

namespace Branch
variable (h : Branch f q t g)
include h
omit [CompleteSpace E] in
lemma zero : ∀ᶠ z in 𝓝 q,f (z,g z) = 0 := by
  have ht : Tendsto g (𝓝 q) (𝓝 t) := h.value ▸ h.analytic.continuousAt.tendsto
  exact ((tendsto_id.prodMk_nhds ht).eventually h.unique).mono fun _ h => h.mpr rfl

omit [CompleteSpace E] in
lemma congr (he : g =ᶠ[𝓝 q] p) : Branch f q t p :=
  ⟨h.analytic.congr he,he.eq_of_nhds.symm.trans h.value,
    (h.unique.and ((continuous_fst.tendsto (q,t)).eventually he)).mono fun _ hh => hh.2 ▸ hh.1⟩

omit [CompleteSpace E] in
lemma nearest (hp : ContinuousAt p q) (he : p q = t) : Branch f q t (chooseRoot f p) := by
  have hz := h.unique
  rw [nhds_prod_eq] at hz
  obtain ⟨S,hS,T,hT,hu⟩ := mem_prod_iff.mp hz
  obtain ⟨r,hr,ht⟩ := Metric.mem_nhds_iff.mp hT
  have hd := (h.analytic.continuousAt.tendsto.sub hp.tendsto).norm
  rw [h.value,he,sub_self,norm_zero] at hd
  refine h.congr ?_
  filter_upwards [h.zero,hS,hd.eventually_le_const (half_pos hr),
    (he ▸ hp.tendsto).eventually (ball_mem_nhds _ (half_pos hr))] with x hx hS hd hp
  have ha : nearestZero (fun s => f (x,p x+s)) = g x - p x := by
    refine nearestZero_eq hd (by rwa [add_sub_cancel]) (fun s hs hh => ?_)
    have hx' : p x+s ∈ T := ht (by
      rw [mem_ball,dist_eq_norm]
      rw [dist_eq_norm] at hp
      rw [show p x+s-t = (p x-t)+s by abel]
      linarith [norm_add_le (p x-t) s])
    have hv := (hu (a:=(x,p x+s)) ⟨hS,hx'⟩).mp hh
    change g x = p x+s at hv
    rw [hv,add_sub_cancel_left]
  simp only [chooseRoot,ha,add_sub_cancel]

omit [CompleteSpace E] in
lemma constant_nearest [ProperSpace K] {c : K} {r : ℝ} (ht : t ∈ ball c r)
    (hc : ∀ s ∈ closedBall c r,ContinuousAt f (q,s))
    (hu : ∀ s ∈ closedBall c r,f (q,s)=0 → s=t) : Branch f q t (chooseRoot f (fun _ => c)) := by
  have hv : ∀ᶠ x in 𝓝 q,∀ s ∈ closedBall c r,f (x,s)=0 → s=g x := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro s hs
    by_cases he : s=t
    · subst s
      exact h.unique.mono fun _ hx hh => (hx.mp hh).symm
    have hn : f (q,s) ≠ 0 := fun hz => he (hu _ hs hz)
    exact ((hc _ hs).tendsto.eventually_ne hn).mono fun _ hx he => (hx he).elim
  refine h.congr ?_
  filter_upwards [h.zero,hv,(h.value ▸ h.analytic.continuousAt.tendsto).eventually (isOpen_ball.mem_nhds ht)] with x hx hv ht
  rw [dist_eq_norm] at ht
  have ha : nearestZero (fun s => f (x,c+s)) = g x - c := by
    refine nearestZero_eq ht.le (by rwa [add_sub_cancel]) (fun s hs hh => ?_)
    rw [← hv _ (by simpa only [mem_closedBall,dist_eq_norm,add_sub_cancel_left] using hs) hh,add_sub_cancel_left]
  simp only [chooseRoot,ha,add_sub_cancel]

end Branch
end Hilbert16.Flags.ImplicitJet
