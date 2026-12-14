module

public import Hilbert16.Elimination.Coordinate
public import Hilbert16.Elimination.Visible
public import Hilbert16.LocalZeros

@[expose] public section

/-!
# A direction and a derivative centre (§8.89, step 3)

Any finite directional order suffices for the descent. On a
rescaled chart the new transverse direction itself will have
strictly smaller order.
-/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination
variable {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {l : Filter P} {f : P × ℝ → ℝ} {t : ℝ} {m : ℕ}

def vertical (f : P × ℝ → ℝ) (k : ℕ) (q : P × ℝ) :=
  jet (fun z => f (q.1,z)) q.2 k

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
@[simp] theorem vertical_zero (f : P × ℝ → ℝ) : vertical f 0 = f := by
  ext q; simp [vertical,jet,iteratedDeriv_zero]

theorem vertical_succ {q : P × ℝ} (hf : DifferentiableAt ℝ (vertical f m) q) :
    vertical f (m+1) q = fderiv ℝ (vertical f m) q (0,1) := by
  obtain ⟨p,t⟩ := q
  have h := congrArg (fun d : ℝ →L[ℝ] ℝ => d 1) (ds_eq hf)
  rw [fderiv_apply_one_eq_deriv] at h
  unfold vertical jet
  rw [iteratedDeriv_succ]
  exact h.symm

theorem analytic_vertical {q : P × ℝ} (hf : AnalyticAt ℝ f q) (k : ℕ) :
    AnalyticAt ℝ (vertical f k) q := by
  induction k with
  | zero => rwa [vertical_zero]
  | succ k ih =>
    let ev := ContinuousLinearMap.apply ℝ ℝ ((0,1) : P × ℝ)
    exact ((ev.analyticAt _).comp ih.fderiv).congr
      (ih.eventually_analyticAt.mono fun z hz => (vertical_succ hz.differentiableAt).symm)

theorem direction [FiniteDimensional ℝ P] (hf : AnalyticAt ℝ f 0)
    (hne : ¬ f =ᶠ[𝓝 0] 0) (hz : f 0 = 0) :
    ∃ (e : (P × ℝ) ≃L[ℝ] (P × ℝ)) (m : ℕ), 0 < m ∧
      (∀ k < m, vertical (f ∘ e) k 0 = 0) ∧ vertical (f ∘ e) m 0 ≠ 0 := by
  obtain ⟨e,he⟩ := WeierstrassCoordinates.vertical_germ hf hne
  let g := fun z : ℝ => f (e (0,z))
  have h₀ : e (0,0) = 0 := e.map_zero
  have hg : AnalyticAt ℝ g 0 := by
    rw [← h₀] at hf
    exact (hf.comp (e.analyticAt _)).comp (analyticAt_const.prod analyticAt_id)
  have hn : analyticOrderAt g 0 ≠ ⊤ := fun h => he (analyticOrderAt_eq_top.mp h)
  obtain ⟨m,hm⟩ := ENat.ne_top_iff_exists.mp hn
  have hd := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hg).mp hm.symm
  refine ⟨e,m,?_,hd⟩
  by_contra! h
  have hm : m = 0 := by omega
  simpa only [hm,iteratedDeriv_zero,g,h₀,hz,ne_eq,not_true_eq_false] using hd.2

/-- The order-m derivative has a nonzero limit and the preceding
derivative has limit zero. The latter becomes the new coordinate. -/
theorem contact (hm : 0 < m) {c : ℝ} (hc : c ≠ 0)
    (ha : ∀ᶠ q in l ×ˢ 𝓝 t, AnalyticAt ℝ f q)
    (hg : Tendsto (vertical f m) (l ×ˢ 𝓝 t) (𝓝 c))
    (hw : Tendsto (vertical f (m-1)) (l ×ˢ 𝓝 t) (𝓝 0)) :
    Nonempty (Coordinate l (vertical f (m-1)) t) := by
  let J : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)
  let L := ContinuousLinearMap.mul ℝ ℝ
  have he : L c = (J : ℝ →L[ℝ] ℝ) := rfl
  have hA := ha.mono fun q hq => analytic_vertical hq (m-1)
  have hD : Tendsto (ds (vertical f (m-1))) (l ×ˢ 𝓝 t) (𝓝 (J : ℝ →L[ℝ] ℝ)) := by
    rw [← he]
    refine ((L.continuous.tendsto c).comp hg).congr' ?_
    filter_upwards [hA] with q hq
    refine ContinuousLinearMap.ext_ring ?_
    change vertical f m q * 1 = fderiv ℝ (vertical f (m-1)) q (0,1)
    rw [mul_one,← vertical_succ hq.differentiableAt,Nat.sub_add_cancel hm]
  exact coordinate J hA hD (hw.comp (tendsto_id.prodMk tendsto_const_nhds))

end Hilbert16.Elimination
