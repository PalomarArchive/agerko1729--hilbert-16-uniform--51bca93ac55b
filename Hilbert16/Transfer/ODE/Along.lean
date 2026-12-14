module

public import Hilbert16.Transfer.ODE.Patch

@[expose] public section

/-! Analytic substitution in the uniform norm at an
arbitrary compact family. Patching is over the compact
index space, independent of the analytic variables. -/

noncomputable section

namespace Hilbert16.Transfer.ODE

open Set Filter Topology Metric
variable {X E F : Type*} [TopologicalSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]

open scoped Classical
variable [CompleteSpace F] {u : C(X,E)} {f : E → F}

theorem lift_along (h : ∀ t, AnalyticAt ℂ f (u t)) :
    ∃ g : C(X,E) → C(X,F), AnalyticAt ℂ g u ∧ ∀ᶠ v in 𝓝 u, ∀ t, g v t = f (v t) := by
  choose r hr g hg he using fun t => patch (u := u) (h t)
  let U := fun t => u ⁻¹' ball (u t) (r t)
  have ht : univ ⊆ ⋃ t, U t := fun t _ => mem_iUnion_of_mem t (mem_ball_self (hr _))
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover U (fun _ => isOpen_ball.preimage u.continuous) ht
  let a : X → C(X,ℝ) := fun t => ⟨fun x => max 0 (r t - dist (u x) (u t)), by fun_prop⟩
  let b : C(X,ℝ) := ∑ t ∈ S, a t
  have hb (x) : 0 < b x := by
    obtain ⟨t,ht,h⟩ := mem_iUnion₂.mp (hS (mem_univ x))
    change dist (u x) (u t) < r t at h
    unfold b
    rw [ContinuousMap.sum_apply]
    exact Finset.sum_pos' (fun _ _ => le_max_left _ _) ⟨t,ht,(sub_pos.mpr h).trans_le (le_max_right _ _)⟩
  let c : C(X,ℝ) := ⟨fun x => (b x)⁻¹,b.continuous.inv₀ (fun x => (hb x).ne')⟩
  let G := fun v => scalar c (∑ t ∈ S,scalar (a t) (g t v))
  refine ⟨G,((scalar c).analyticAt _).comp (Finset.analyticAt_fun_sum _ fun t _ =>
    ((scalar (a t)).analyticAt _).comp (hg t)),?_⟩
  filter_upwards [(eventually_all_finset S).mpr (fun t _ => he t)] with v hv x
  have ht (t) (ht : t ∈ S) : scalar (a t) (g t v) x = (a t x:ℂ) • f (v x) := by
    rw [scalar_apply]
    by_cases hh : dist (u x) (u t) < r t
    · rw [hv _ ht _ hh]
    have he : a t x = 0 := max_eq_left (sub_nonpos.mpr (le_of_not_gt hh))
    simp [he]
  unfold G
  rw [scalar_apply,ContinuousMap.sum_apply,Finset.sum_congr rfl ht,← Finset.sum_smul,← Complex.ofReal_sum,
    ← ContinuousMap.sum_apply,smul_smul]
  change ((↑((b x)⁻¹):ℂ)*↑(b x)) • f (v x) = _
  simp [(hb x).ne']

/-- Pointwise substitution, totalized outside its natural domain. -/
def substitute (f : E → F) (u : C(X,E)) : C(X,F) :=
  if h : Continuous (f ∘ u) then ⟨f ∘ u,h⟩ else 0

omit [CompactSpace X] [NormedSpace ℂ E] [NormedSpace ℂ F] [CompleteSpace F] in
lemma substitute_apply (h : ∀ t, ContinuousAt f (u t)) (x) : substitute f u x = f (u x) := by
  have hc := continuous_iff_continuousAt.mpr fun t => (h t).comp u.continuous.continuousAt
  rw [substitute,dite_eq_left hc]; rfl

theorem substitution (h : ∀ t, AnalyticAt ℂ f (u t)) :
    AnalyticAt ℂ (substitute f) u ∧ ∀ᶠ v in 𝓝 u, ∀ t, substitute f v t = f (v t) := by
  obtain ⟨g,hg,he⟩ := lift_along h
  have ht : g =ᶠ[𝓝 u] substitute f := by
    filter_upwards [he] with v hv
    have hc : Continuous (f ∘ v) := (g v).continuous.congr hv
    rw [substitute,dite_eq_left hc]
    exact ContinuousMap.ext hv
  exact ⟨hg.congr ht,ht.and he |>.mono fun _ hv => hv.1 ▸ hv.2⟩

theorem substitution_deriv (h : ∀ t, AnalyticAt ℂ f (u t)) (v : C(X,E)) (t : X) :
    fderiv ℂ (substitute f) u v t = fderiv ℂ f (u t) (v t) := by
  obtain ⟨ha,he⟩ := substitution h
  let k := ContinuousMap.evalCLM ℂ (M := E) t
  let l := ContinuousMap.evalCLM ℂ (M := F) t
  have hs : l ∘ substitute f =ᶠ[𝓝 u] f ∘ k := he.mono fun _ h => h t
  have hz := hs.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ l.differentiableAt ha.differentiableAt,fderiv_comp u (show DifferentiableAt ℂ f (k u) from (h t).differentiableAt)
    k.differentiableAt,l.fderiv,k.fderiv] at hz
  exact DFunLike.congr_fun hz v

end Hilbert16.Transfer.ODE

