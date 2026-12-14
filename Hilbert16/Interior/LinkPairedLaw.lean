module

public import Hilbert16.Interior.LinkDualEquation
public import Hilbert16.Interior.LinkSlope
public import Hilbert16.Interior.LinkPacketEval

@[expose] public section

/-! # The displaced scalar solution when both lengths have the same leading clock -/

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

def Actual (ε : ℝ) (P : Profile I) (R : RealKey Q I → ℝ) (y : RealKey Q I) (s ℓ b : ℝ) :=
  ∃ u : ℝ → ℝ, u 0 = y.2.2 ∧ u 1 = b ∧ ∀ t ∈ Time, |u t| ≤ ε ∧ HasDerivAt u (field P R y s ℓ t (u t)) t

theorem Equation.paired (hr : W.r = L.r) (hd : Principal P (slope L W) A)
    (hy : dist T.value (p,0,0) < H.ε)
    (he : ∀ᶠ y in near C X, let x := arg C q y
      AnalyticAt ℝ f x ∧ Actual H.ε P R (k x) (w x/v x) (v x) (f x)) :
    Displaced C q f := by
  let d := slope L W
  let F := (H.model d).family
  obtain ⟨M,hM⟩ := admitted H.T P H.positive hd
  have hj := H.inside _ hy.le d
  obtain ⟨g,hg⟩ := paired_clock L W v w F hr hM T.hol (T.starts.symm ▸ hj)
  have hu := (relative_near q v w L (relative_eq L W hr)).eventually (hd.near H.positive)
  have ht : Step C q (fun x => f x / scale H.T) := by
    refine ⟨_,_,hg,?_⟩
    filter_upwards [hu,(high C q v L).eventually_gt_atTop 0,(T.limit.dist tendsto_const_nhds).eventually_lt_const hy,he]
      with y hu hv hy he
    let x := arg C q y
    obtain ⟨u,hi,h₁,h₀⟩ := he.2
    change 0 < v x at hv
    have hh := H.read d hu hv hy.le hi h₀
    rw [h₁] at hh
    rw [action_eq,action_eq,T.same]
    simp only [comp_apply,← map_add]
    change F.endpt (((↑(w x)-(d:ℂ)*↑(v x))/↑(v x),↑(v x)),(form D I).toC (k x)) = _
    have hval : ((↑(w x)-(d:ℂ)*↑(v x))/↑(v x):ℂ) = ↑(w x/v x-d) := by
      have hv' : (v x:ℂ) ≠ 0 := by exact_mod_cast hv.ne'
      push_cast
      field_simp
    rw [hval]
    exact hh
  have h := ht.packet.map (U := fun y : ℝ => y*scale H.T) (fun _ => analyticAt_id.mul analyticAt_const)
  have hf : Step C q f := h.congr (.of_forall fun _ => div_mul_cancel₀ _ (scale_pos H.T).ne')
  exact hf.done (he.mono fun _ h => h.1)

end Hilbert16.Interior.Links.Dual

