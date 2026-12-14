module

public import Hilbert16.Flags.Intrinsic.NearestGerm

@[expose] public section

/-! Jointly analytic regular real roots near moving samples,
with one selection valid at every late sample. -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.ImplicitJet
variable {K E : Type} [RCLike K] [NormedAddCommGroup E] [NormedSpace K E]

def verticalD (f : E × K → K) (w : E × K) := deriv (fun s => f (w.1,s)) w.2

lemma vertical_eq {f : E × K → K} {w} (h : AnalyticAt K f w) :
    verticalD f w = fderiv K f w (0,1) := by
  obtain ⟨x,t⟩ := w
  change AnalyticAt K f (x,t) at h
  exact (h.differentiableAt.hasFDerivAt.comp t (hasFDerivAt_prodMk_right x t)).hasDerivAt.deriv

variable {α X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {l : Filter α} {a : α → X} {b c : ℝ} {f : α → X × ℝ → ℝ}

def realRoot (b : ℝ) (f : X × ℝ → ℝ) := chooseRoot f (fun _ => b)

theorem real_branch (hc : c ≠ 0)
    (ha : ∀ᶠ p in l ×ˢ 𝓝 b, AnalyticAt ℝ (f p.1) (a p.1,p.2))
    (hd : Tendsto (fun p : α × ℝ => verticalD (f p.1) (a p.1,p.2)) (l ×ˢ 𝓝 b) (𝓝 c))
    (hz : Tendsto (fun x => f x (a x,b)) l (𝓝 0)) :
    Tendsto (fun x => realRoot b (f x) (a x)) l (𝓝 b) ∧
    (∀ᶠ x in l, Branch (f x) (a x) (realRoot b (f x) (a x)) (realRoot b (f x))) ∧
    ∀ᶠ p in l ×ˢ 𝓝 b,f p.1 (a p.1,p.2) = 0 → p.2 = realRoot b (f p.1) (a p.1) := by
  let H := fun x s => f x (a x,b+s)
  let d := fun p : α × ℝ => verticalD (f p.1) (a p.1,b+p.2)
  have ht : Tendsto (fun p : α × ℝ => (p.1,b+p.2)) (l ×ˢ 𝓝 0) (l ×ˢ 𝓝 b) :=
    tendsto_fst.prodMk (by simpa only [add_zero] using (show Tendsto Prod.snd (l ×ˢ 𝓝 (0:ℝ)) _ from tendsto_snd).const_add b)
  have hh : ∀ᶠ p in l ×ˢ 𝓝 0,HasDerivAt (H p.1) (d p) p.2 := by
    filter_upwards [ht.eventually ha] with p hp
    have hu : AnalyticAt ℝ (fun t => f p.1 (a p.1,t)) (b+p.2) :=
      hp.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    have he := hu.differentiableAt.hasDerivAt.comp p.2 ((hasDerivAt_id' p.2).const_add b)
    rw [mul_one] at he
    exact he
  obtain ⟨hl,hr,hu⟩ := nearestZero.real_solve hc hh (hd.comp ht) (by simpa only [H,add_zero] using hz)
  have hl : Tendsto (fun x => realRoot b (f x) (a x)) l (𝓝 b) := by
    have ht := hl.const_add b
    rw [add_zero] at ht
    exact ht
  have hv : ∀ᶠ p in l ×ˢ 𝓝 b,f p.1 (a p.1,p.2)=0 → p.2=realRoot b (f p.1) (a p.1) := by
    have ht : Tendsto (fun p : α × ℝ => (p.1,p.2-b)) (l ×ˢ 𝓝 b) (l ×ˢ 𝓝 0) :=
      tendsto_fst.prodMk (by simpa only [sub_self] using (show Tendsto Prod.snd (l ×ˢ 𝓝 b) _ from tendsto_snd).sub_const b)
    filter_upwards [ht.eventually hu] with p hp he
    have hq : H p.1 (p.2-b) = 0 := by simpa only [H,add_sub_cancel] using he
    exact (add_sub_cancel b p.2).symm.trans (congrArg (b+·) (hp hq))
  refine ⟨hl,?_,hv⟩
  obtain ⟨S,hS,T,hT,h⟩ := mem_prod_iff.mp (ha.and hv)
  obtain ⟨r,hr',ht⟩ := nhds_basis_closedBall.mem_iff.mp hT
  filter_upwards [hS,hr,hl.eventually (ball_mem_nhds _ hr'),
    ((hd.comp (tendsto_id.prodMk hl)).eventually (eventually_ne_nhds hc))] with x hx hz ht' hd
  have hq (s) (hs : s ∈ closedBall b r) := h (a:=(x,s)) ⟨hx,ht hs⟩
  obtain ⟨g,hg⟩ := regular (hq _ (ball_subset_closedBall ht')).1 hz hd
  exact hg.constant_nearest ht' (fun _ hs => (hq _ hs).1.continuousAt) (fun _ hs => (hq _ hs).2)

end Hilbert16.Flags.ImplicitJet
