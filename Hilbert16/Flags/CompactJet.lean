module

public import Hilbert16.Transfer.ODE.Along

@[expose] public section

/-! Smooth and analytic compact families in the uniform norm. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace Hilbert16.Transfer.CompactJet
variable {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  (S : Set F) [CompactSpace S] {a : E} {f : E × F → G}

def bundle (f : E × F → G) (a : E) : C(S,G) :=
  ODE.substitute f ⟨fun t => (a,t.val),by fun_prop⟩

omit [CompactSpace S] in
lemma apply (h : ∀ t ∈ S, ContinuousAt f (a,t)) (t : S) :
    bundle S f a t = f (a,t.val) := ODE.substitute_apply (fun t => h _ t.property) t

lemma uniform {P : E → F → Prop} (h : ∀ t ∈ S, ∀ᶠ x in 𝓝 (a,t), P x.1 x.2) :
    ∀ᶠ x in 𝓝 a, ∀ t ∈ S, P x t :=
  isCompact_iff_compactSpace.mpr inferInstance |>.eventually_forall_of_forall_eventually h

lemma near {h : E × F → G} (hh : ∀ t ∈ S, ContinuousAt h (a,t)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x in 𝓝 a, ∀ t ∈ S, ‖h (x,t)-h (a,t)‖ ≤ ε := by
  apply uniform
  intro t ht
  have hv := hh t ht
  have hg : ContinuousAt (fun x : E × F => ‖h x-h (a,x.2)‖) (a,t) :=
    (hv.sub (hv.comp_of_eq (continuousAt_const.prodMk continuousAt_snd) rfl)).norm
  exact (hg.eventually_lt continuousAt_const (by simpa using he)).mono (fun _ h => h.le)

section Real
variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]

def diff (f : E × F → G) (a : E) : E →L[ℝ] C(S,G) :=
  let D := bundle S (fderiv ℝ f) a
  let M : E →ₗ[ℝ] C(S,G) :=
    { toFun v := ⟨fun t => D t (v,0),by fun_prop⟩
      map_add' v w := by
        ext t; change D t (v+w,0) = D t (v,0)+D t (w,0)
        rw [← map_add]; simp
      map_smul' c v := by
        ext t; change D t (c • v,0) = c • D t (v,0)
        rw [← map_smul]; simp }
  M.mkContinuous ‖D‖ (fun v => (ContinuousMap.norm_le _ (by positivity)).mpr fun t => by
    change ‖D t (v,0)‖ ≤ _
    simpa using (D t).le_of_opNorm_le (D.norm_coe_le_norm t) (v,0))

lemma diff_apply (hf : ∀ t ∈ S, ContDiffAt ℝ 1 f (a,t)) (v : E) (t : S) :
    diff S f a v t = fderiv ℝ f (a,t.val) (v,0) := by
  change bundle S (fderiv ℝ f) a t (v,0) = _
  rw [apply S (fun t ht => (hf t ht).continuousAt_fderiv one_ne_zero)]

lemma continuous_diff (hf : ∀ t ∈ S, ContDiffAt ℝ 1 f (a,t)) :
    ContinuousAt (diff S f) a := by
  refine Metric.continuousAt_iff'.mpr fun ε he => ?_
  have hc := uniform S (P := fun x t => ContDiffAt ℝ 1 f (x,t))
    (fun t ht => (hf t ht).eventually (by simp))
  have hd := near S (fun t ht => (hf t ht).continuousAt_fderiv one_ne_zero) (half_pos he)
  filter_upwards [hc,hd] with x hx hd
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ (half_lt_self he)
  apply ContinuousLinearMap.opNorm_le_bound _ (half_pos he).le
  intro v
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
  change ‖diff S f x v t - diff S f a v t‖ ≤ _
  rw [diff_apply S hx,diff_apply S hf]
  simpa using (fderiv ℝ f (x,t.val)-fderiv ℝ f (a,t.val)).le_of_opNorm_le (hd t.val t.property) (v,0)

lemma derivative (hf : ∀ t ∈ S, ContDiffAt ℝ 1 f (a,t)) :
    HasFDerivAt (bundle S f) (diff S f a) a := by
  refine hasFDerivAt_iff_isLittleO.mpr (Asymptotics.IsLittleO.of_bound fun ε he => ?_)
  have hc := uniform S (P := fun x t => ContDiffAt ℝ 1 f (x,t))
    (fun t ht => (hf t ht).eventually (by simp))
  have hg : ∀ᶠ x in 𝓝 a, ∀ t ∈ S, ‖f (x,t)-f (a,t)-fderiv ℝ f (a,t) (x-a,0)‖ ≤ ε*‖x-a‖ := by
    apply uniform
    intro t ht
    let D := fderiv ℝ f (a,t)
    have hh := ((hf t ht).hasStrictFDerivAt one_ne_zero).isLittleO.def (half_pos he)
    have ha : Tendsto (fun z : E × F => (a,z.2)) (𝓝 (a,t)) (𝓝 (a,t)) :=
      (continuousAt_const.prodMk continuousAt_snd).tendsto
    have hd := Metric.continuousAt_iff'.mp ((hf t ht).continuousAt_fderiv one_ne_zero) _ (half_pos he)
    filter_upwards [(tendsto_id.prodMk_nhds ha).eventually hh,ha.eventually hd] with w hw hd
    obtain ⟨x,s⟩ := w
    have h₁ : ‖f (x,s)-f (a,s)-D (x-a,0)‖ ≤ (ε/2)*‖x-a‖ := by simpa using hw
    rw [dist_comm,dist_eq_norm] at hd
    have h₂ : ‖D (x-a,0)-fderiv ℝ f (a,s) (x-a,0)‖ ≤ (ε/2)*‖x-a‖ := by
      simpa using (D-fderiv ℝ f (a,s)).le_of_opNorm_le hd.le (x-a,0)
    calc
      _ ≤ ‖f (x,s)-f (a,s)-D (x-a,0)‖ + ‖D (x-a,0)-fderiv ℝ f (a,s) (x-a,0)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by linarith
  filter_upwards [hc,hg] with x hx hg
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
  change ‖bundle S f x t - bundle S f a t - diff S f a (x-a) t‖ ≤ _
  rw [apply S (fun t ht => (hx t ht).continuousAt),apply S (fun t ht => (hf t ht).continuousAt),diff_apply S hf]
  exact hg _ t.property

theorem smooth (hf : ∀ t ∈ S, ContDiffAt ℝ 1 f (a,t)) : ContDiffAt ℝ 1 (bundle S f) a := by
  refine contDiffAt_one_iff.mpr ⟨diff S f,{x | ∀ t ∈ S, ContDiffAt ℝ 1 f (x,t)},?_,
    fun _ hx => (continuous_diff S hx).continuousWithinAt,fun _ hx => derivative S hx⟩
  exact uniform S (P := fun x t => ContDiffAt ℝ 1 f (x,t)) (fun t ht => (hf t ht).eventually (by simp))

end Real

section Complex
variable [NormedSpace ℂ E] [NormedSpace ℂ F] [NormedSpace ℂ G] [CompleteSpace G]

theorem analytic (hf : ∀ t ∈ S, AnalyticAt ℂ f (a,t)) : AnalyticAt ℂ (bundle S f) a := by
  let M : E →ₗ[ℂ] C(S,E × F) :=
    { toFun x := ContinuousMap.const _ (x,0)
      map_add' x y := by ext <;> simp
      map_smul' c x := by ext <;> simp }
  let R := M.mkContinuous 1 (fun x => (ContinuousMap.norm_le _ (by positivity)).mpr fun _ => by simp [M])
  let W : C(S,E × F) := ⟨fun t => (0,t.val),by fun_prop⟩
  let H : E → C(S,E × F) := fun x => ⟨fun t => (x,t.val),by fun_prop⟩
  have he : H = fun x => R x + W := by funext x; ext <;> simp [H,R,M,W]
  have ha : AnalyticAt ℂ H a := by rw [he]; exact (R.analyticAt _).add analyticAt_const
  exact (ODE.substitution (u := H a) (fun t => hf _ t.property)).1.comp ha

end Complex
end Hilbert16.Transfer.CompactJet

