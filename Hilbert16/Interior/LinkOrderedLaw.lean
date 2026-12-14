module

public import Hilbert16.Interior.LinkWeak
public import Hilbert16.Interior.LinkOrderedClock
public import Hilbert16.Interior.LinkPairedLaw

@[expose] public section

/-! # The displaced scalar solution at limiting slope zero -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Interior.Links.Dual
open Transfer Transfer.Cluster
variable {I Q Y : Type} [Fintype I] [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] [CompleteSpace Y]
    {D : RealForm Q Y} {P : Profile I} {R : RealKey Q I → ℝ} {p : Q} {A : ℝ}
    (H : Equation D P R p A)
    {m : ℕ} {z : ℕ → Fin m → ℝ} {C : Elimination.Flagged z}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {q : (Fin m → ℝ) →L[ℝ] X} {k : X →L[ℝ] RealKey Q I} (T : Key C q k (form D I))
    {v w : X →L[ℝ] ℝ} (L : Bridge.Clock C (v ∘ q ∘ C.back)) (W : Bridge.Clock C (w ∘ q ∘ C.back))
    {f : X → ℝ}

theorem Equation.ordered (hr : W.r < L.r) (hs : Split C L.r W.r) (hd : Origin P A)
    (hy : dist T.value (p,0,0) < H.ε)
    (he : ∀ᶠ y in near C X, let x := arg C q y
      AnalyticAt ℝ f x ∧ Actual H.ε P R (k x) (w x/v x) (v x) (f x)) :
    Displaced C q f := by
  obtain ⟨e,V,ho,hv,ha,hp⟩ := H.reserve
  let F := (H.model 0).family.restrict V ho hv
  obtain ⟨M,hM⟩ := Dual.small H.T H.positive hd
  have hM' : F.Small M := ⟨hM.rates,hM.fast⟩
  have hj := hp (mem_closedBall.mpr hy.le)
  obtain ⟨g,hg⟩ := ordered_clock L W v w F hr hs hM' ha T.hol (T.starts.symm ▸ hj)
  have hu := (relative_near q v w L (relative_lt L W hr)).eventually (hd.near H.positive)
  have ht : Step C q (fun x => f x / scale H.T) := by
    refine ⟨_,_,hg,?_⟩
    filter_upwards [hu,(high C q w W).eventually_ge_atTop 0,(high C q v L).eventually_gt_atTop 0,(T.limit.dist tendsto_const_nhds).eventually_lt_const hy,he]
      with y hu hw hv hy he
    let x := arg C q y
    obtain ⟨u,hi,h₁,h₀⟩ := he.2
    change 0 < v x at hv
    have hh := H.read 0 (hu (div_nonneg hw hv.le)) hv hy.le hi h₀
    rw [h₁] at hh
    rw [action_eq,action_eq,T.same]
    simp only [comp_apply,← map_add]
    change F.endpt ((↑(w x)/↑(v x),↑(v x)),(form D I).toC (k x)) = _
    rw [sub_zero,Complex.ofReal_div] at hh
    exact hh
  have h := ht.packet.map (U := fun y : ℝ => y*scale H.T) (fun _ => analyticAt_id.mul analyticAt_const)
  have hf : Step C q f := h.congr (.of_forall fun _ => div_mul_cancel₀ _ (scale_pos H.T).ne')
  exact hf.done (he.mono fun _ h => h.1)

end Hilbert16.Interior.Links.Dual
