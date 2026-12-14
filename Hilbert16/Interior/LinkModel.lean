module

public import Hilbert16.Interior.LinkEquation

@[expose] public section

/-! # A single complex one-rate transfer valid above a fixed threshold -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Interior.Links
open Transfer
variable {Q Y : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y]
  [CompleteSpace Y] {n : ℕ}

def coordinates (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] :
    RealForm X (Fin (Module.finrank ℝ X) → ℂ) :=
  (RealForm.scalar.pi _).pull (ContinuousLinearEquiv.ofFinrankEq (by simp))

structure Passage (A : RealForm Q Y) (E : Profile n) (R : Phase Q n → ℝ) (p : Q) where
  grid : Unit E
  d : ℝ
  D : Data (ball (A.toC p,0,0) d)
  ε : ℝ
  pos : 0 < ε
  inside : ∀ w : Param Q n, dist w (p,0,0) ≤ ε → (param A n).toC w ∈ ball (A.toC p,0,0) d
  regular : ∀ w : Param Q n, dist w (p,0,0) ≤ ε → ∀ t ∈ Time, AnalyticAt ℝ R ((w.1,t),w.2)
  field : D.L.field = W A grid R ∘ grid.weights.pull amplitudes
  input : D.L.input = Layer.Weights.start initial
  small : ε ≤ D.L.radius
  threshold : ℝ
  positive : 0 < threshold
  actual : ∀ L > threshold, ∀ y ∈ ball (A.toC p,0,0) d, D.Endpoint (↑(grid.s*L)) y

variable (A : RealForm Q Y) {E : Profile n} {R : Phase Q n → ℝ} {p : Q}

theorem passage (h : Bridge.listed E) (hr : ∀ t ∈ Time, AnalyticAt ℝ R ((p,t),0,0)) :
    Nonempty (Passage A E R p) := by
  obtain ⟨G⟩ := unit h
  obtain ⟨d,hd,D,hf,hi⟩ := data A G R hr
  obtain ⟨N,hN,he⟩ := uniform G D
  have hc : ∀ᶠ w : Param Q n in 𝓝 (p,0,0), ∀ t ∈ Time, AnalyticAt ℝ R ((w.1,t),w.2) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    exact ((continuousAt_fst.fst.prodMk continuousAt_snd).prodMk continuousAt_fst.snd).eventually
      (hr t ht).eventually_analyticAt
  have hm : (param A n).toC (p,0,0) ∈ ball (A.toC p,0,0) d := by
    change (A.toC p,(RealForm.scalar.pi (Fin n)).toC 0,RealForm.scalar.toC 0) ∈ _
    simpa using hd
  have hb := (param A n).toC.continuous.continuousAt.eventually (isOpen_ball.eventually_mem hm)
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp (hb.and hc)
  let ε := min (r/2) D.L.radius
  have hk : ε < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  exact ⟨⟨G,d,D,ε,lt_min (half_pos hr) D.L.rpos,fun _ h' => (h (h'.trans_lt hk)).1,
    fun _ h' => (h (h'.trans_lt hk)).2,hf,hi,min_le_right _ _,N,hN,he⟩⟩

omit [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] in
theorem small_param {y : Param Q n} {d : ℝ} :
    dist y (p,0,0) ≤ d ↔ dist y.1 p ≤ d ∧ ‖y.2.1‖ ≤ d ∧ |y.2.2| ≤ d := by
  simp only [Prod.dist_eq,max_le_iff,dist_zero_right,Real.norm_eq_abs]

variable {A} (H : Passage A E R p)

def Passage.endpoint (L : ℝ) (y : Param Q n) := H.D.endpt (↑(H.grid.s*L),(param A n).toC y)

omit [CompleteSpace Y] in
theorem Passage.read {L : ℝ} {y : Param Q n} (hL : H.threshold < L) (hy : dist y (p,0,0) ≤ H.ε)
    {z : ℝ → ℝ} (hi : z 0 = y.2.2)
    (he : ∀ t ∈ Time, |z t| ≤ H.ε ∧ HasDerivAt z (pure E R L y t (z t)) t) :
    H.endpoint L y = z 1 := by
  refine agreement A H.grid R H.D H.field H.input (H.actual L hL _ (H.inside _ hy)) hi ?_
  intro t ht
  obtain ⟨hb,hd⟩ := he t ht
  have hh := small_param.mp hy
  have ha := (E.norm_val_le y.2.1 (H.positive.trans hL).le ht).trans hh.2.1
  have hk (a : Amplitudes n) (h : ‖a‖ ≤ H.ε) := H.regular (y.1,a,z t) (small_param.mpr ⟨hh.1,h,hb⟩) t ht
  exact ⟨hb.trans H.small,hd,hk _ ha,hk 0 (by simpa using H.pos.le)⟩

end Hilbert16.Interior.Links
