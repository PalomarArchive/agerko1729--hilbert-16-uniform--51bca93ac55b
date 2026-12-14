module

public import Hilbert16.Interior.LinkEquation
public import Hilbert16.Transfer.Slow.Germ

@[expose] public section

/-! # Complexification of the real constant-damping equation -/

noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Stable
open Transfer
variable {P Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    (A : RealForm P Y) (R : P × Dulac.Plane → ℝ) (p : P)

def phase := A.prod (RealForm.scalar.prod RealForm.scalar)

def field (w : Slow.Phase ((Y × ℂ) × ℂ)) :=
  (phase A).extension R (w.1.1.1.1,w.1.2,w.2)

structure Equation where
  d : ℝ
  D : Slow.Data (ball (A.toC p,(0:ℂ)) d)
  velocity : D.L.field = field A R
  input : D.L.initial = fun w => w.1.2
  ε : ℝ
  pos : 0 < ε
  small : ε ≤ D.L.radius
  inside : ∀ y : P × ℝ, dist y (p,0) ≤ ε → (A.prod RealForm.scalar).toC y ∈ ball (A.toC p,0) d
  regular : ∀ y : P × ℝ, dist y (p,0) ≤ ε → ∀ t ∈ Time, AnalyticAt ℝ R (y.1,t,y.2)

theorem equation (h : ∀ t ∈ Time, AnalyticAt ℝ R (p,t,0)) : Nonempty (Equation A R p) := by
  have ha (t : ODE.Time) : AnalyticAt ℂ (field A R) ((((A.toC p,0),0),ODE.clock t),0) := by
    have hf := ((phase A).extended (h t t.2)).1
    exact hf.comp_of_eq ((analyticAt_fst.comp (analyticAt_fst.comp (analyticAt_fst.comp analyticAt_fst))).prod
      ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)) (by
        change (A.toC p,ODE.clock t,(0:ℂ)) = (A.toC p,ODE.clock t,(↑(0:ℝ):ℂ))
        rw [Complex.ofReal_zero])
  obtain ⟨d,hd,D,hf,hi⟩ := Slow.exists_data ha (a := fun w => w.1.2)
    (analyticAt_snd.comp analyticAt_fst) rfl
  have hc : ∀ᶠ y : P × ℝ in 𝓝 (p,0), ∀ t ∈ Time, AnalyticAt ℝ R (y.1,t,y.2) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    exact (continuousAt_fst.fst.prodMk (continuousAt_snd.prodMk continuousAt_fst.snd)).eventually
      (h _ ht).eventually_analyticAt
  have hm : (A.prod RealForm.scalar).toC (p,0) ∈ ball (A.toC p,0) d := by
    change (A.toC p,RealForm.scalar.toC 0) ∈ _
    simpa using hd
  have hb := (A.prod RealForm.scalar).toC.continuous.continuousAt.eventually (isOpen_ball.eventually_mem hm)
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp (hb.and hc)
  let ε := min (r/2) D.L.radius
  have hk : ε < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  exact ⟨⟨d,D,hf,hi,ε,lt_min (half_pos hr) D.rpos,min_le_right _ _,fun _ h' => (h (h'.trans_lt hk)).1,
    fun _ h' => (h (h'.trans_lt hk)).2⟩⟩

variable {A R p} [CompleteSpace Y] (H : Equation A R p)

theorem Equation.read {W : ℝ} (hW : H.D.far < W) {y : P} (hy : dist y p ≤ H.ε) {z : ℝ → ℝ}
    (he : ∀ t ∈ Time, |z t| ≤ H.ε ∧ HasDerivAt z (-W*z t + R (y,t,z t)) t) :
    H.D.endpt (↑W,(A.prod RealForm.scalar).toC (y,z 0)) = z 1 := by
  have hm (t) (ht : t ∈ Time) : dist (y,z t) (p,0) ≤ H.ε := by
    simpa [Prod.dist_eq] using And.intro hy (he t ht).1
  refine H.D.endpt_eq (f := fun t => (z t:ℂ)) ⟨hW,H.inside _ (hm 0 ⟨le_rfl,zero_le_one⟩)⟩ ?_ ?_ ?_
  · rw [Slow.Data.input,H.input]; rfl
  · intro t
    simpa using (he t t.2).1.trans H.small
  intro t
  obtain ⟨_,hd⟩ := he t t.2
  refine (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt _ hd).congr_deriv ?_
  rw [Slow.Data.velocity,H.velocity]
  change (↑(-W*z t + R (y,t,z t)):ℂ) = -(W:ℂ)*↑(z t)+(phase A).extension R ((phase A).toC (y,t,z t))
  rw [((phase A).extended (H.regular _ (hm _ t.2) _ t.2)).2]
  push_cast
  rfl

end Hilbert16.Interior.Links.Stable
