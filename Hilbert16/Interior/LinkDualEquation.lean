module

public import Hilbert16.Interior.LinkDualValue
public import Hilbert16.Transfer.Residue.Reach

@[expose] public section

/-! # A common slope-independent normalization for real two-rate solutions -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Interior.Links.Dual
open Transfer Transfer.Cluster
variable {I Q Y : Type} [Fintype I] [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    (D : RealForm Q Y) (P : Profile I) (R : RealKey Q I → ℝ) (p : Q) (A : ℝ)

structure Equation where
  T : Taylor D R p
  positive : 0 < A
  ε : ℝ
  pos : 0 < ε
  small : ε ≤ scale T
  inside : ∀ y : RealKey Q I, dist y (p,0,0) ≤ ε → ∀ d, (form D I).toC y ∈ (input T P positive d).domain
  regular : AnalyticOnNhd ℝ R (closedBall (p,0,0) ε)
  reserve : ∃ (e : ℝ) (V : Set _) (ho : IsOpen V) (hs : V ⊆ (input T P positive 0).domain),
    ((input T P positive 0).family.restrict V ho hs).Reach e ∧
      MapsTo (form D I).toC (closedBall (p,0,0) ε) V

theorem equation (hA : 0 < A) (h : AnalyticAt ℝ R (p,0,0)) : Nonempty (Equation D P R p A) := by
  obtain ⟨T⟩ := taylor D R p h
  have hk : (form D I).toC (p,0,0) = center D (I := I) p := by
    change (D.toC p,(RealForm.scalar.pi I).toC 0,RealForm.scalar.toC 0) = _
    simp [center]
  let B := input T P hA 0
  obtain ⟨e,V,ho,hs,hp,ha⟩ := B.reach
  have hi : ∀ᶠ y in 𝓝 (p,0,0), (form D I).toC y ∈ V :=
    ((form D I).toC.continuous.tendsto _).eventually (ho.mem_nhds (hk.symm ▸ hp))
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp (hi.and h.eventually_analyticAt)
  let ε := min (r/2) (scale T)
  have hh : ε < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  refine ⟨⟨T,hA,ε,lt_min (half_pos hr) (scale_pos T),min_le_right _ _,fun y hy d => ?_,
    fun _ hy => (he ((mem_closedBall.mp hy).trans_lt hh)).2,
    e,V,ho,hs,ha,fun _ hy => (he ((mem_closedBall.mp hy).trans_lt hh)).1⟩⟩
  rw [domain_eq]
  exact hs (he (hy.trans_lt hh)).1

def field (y : RealKey Q I) (s L t z : ℝ) :=
  let a := rates P y.2.1 s L t
  L * (R (y.1,a,z) - R (y.1,drop P a,z) - rate P.damp s*z)

variable {D P R p A} (H : Equation D P R p A)

abbrev Equation.model (d : ℝ) := input H.T P H.positive d

theorem Equation.read (d : ℝ) {s L : ℝ} (hm : Margin P s A) (hL : 0 < L)
    {y : RealKey Q I} (hy : dist y (p,0,0) ≤ H.ε) {z : ℝ → ℝ} (hi : z 0 = y.2.2)
    (h : ∀ t ∈ Time, |z t| ≤ H.ε ∧ HasDerivAt z (field P R y s L t (z t)) t) :
    (H.model d).family.endpt ((↑(s-d),↑L),(form D I).toC y) = ↑(z 1 / scale H.T) := by
  refine (H.model d).normalized (interior_subset (H.inside y hy d)) (fast P hm d) hL
    (v := fun t => (↑(z t / scale H.T):ℂ)) ?_ ?_ ?_
  · rw [hi,Complex.ofReal_div]; rfl
  · intro t
    rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos (scale_pos H.T),div_le_one (scale_pos H.T)]
    exact (h t t.2).1.trans H.small
  intro t
  obtain ⟨hb,hd⟩ := h t t.2
  have ha (a : I → ℝ) (h : ‖a‖ ≤ ‖y.2.1‖) : AnalyticAt ℝ R (y.1,a,z t) := by
    apply H.regular
    simp only [mem_closedBall,Prod.dist_eq,dist_zero_right,max_le_iff,Real.norm_eq_abs] at hy ⊢
    exact ⟨hy.1,h.trans hy.2.1,hb⟩
  have hv := small_rates P hm hL.le t.2 y.2.1
  let a := rates P y.2.1 s L t
  dsimp only
  rw [state_real,erased,carrier_real y _ _ (ha _ hv),carrier_real y _ _ (ha _ ((small_drop P a).trans hv))]
  refine (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt _ (hd.div_const (scale H.T))).congr_deriv ?_
  change ↑(field P R y s L t (z t) / scale H.T) = (L:ℂ)*
    ((scale H.T:ℂ)⁻¹*(↑(R (y.1,a,z t))-↑(R (y.1,drop P a,z t))) - value (shift d P.damp) (↑(s-d)) * ↑(z t/scale H.T))
  rw [value_shift]
  unfold field a
  push_cast
  ring

end Hilbert16.Interior.Links.Dual
