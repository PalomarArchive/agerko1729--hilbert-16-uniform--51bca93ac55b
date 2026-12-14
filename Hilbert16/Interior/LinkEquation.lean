module

public import Hilbert16.Interior.LinkLayers

@[expose] public section

/-! # Agreement with actual scalar transfers for all sufficiently large lengths -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Interior.Links
open Transfer
variable {Q Y : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y]
  (A : RealForm Q Y) {n : ℕ} {E : Profile n} (G : Unit E) (R : Phase Q n → ℝ)
  {J : Set (ComplexParam Y n)} (D : Data J)

theorem real_domain {X : Type} {l : Filter X} {V : X → ℝ} (h : Tendsto V l atTop) :
    One.Domain l (fun x => (V x:ℂ)) := by
  refine One.Domain.build h ?_ zero_lt_one (.of_forall fun x => by simp)
  intro c hc
  refine ⟨Real.log c⁻¹,?_⟩
  filter_upwards [h.eventually_ge_atTop 0] with x hx
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx,neg_mul,sub_neg_eq_add,Real.exp_add,
    Real.exp_log (inv_pos.mpr hc),le_inv_mul_iff₀ hc]
  linarith [Real.add_one_le_exp (c*V x)]

omit [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] in
theorem uniform [CompleteSpace Y] :
    ∃ N > (0:ℝ), ∀ L > N, ∀ y ∈ J, D.Endpoint (↑(G.s*L)) y := by
  let X := ℝ × J
  let l := Filter.comap (Prod.fst : X → ℝ) atTop
  have hv : Tendsto (fun x : X => G.s*x.1) l atTop := tendsto_comap.const_mul_atTop G.pos
  have h := D.eventually_endpoint (real_domain hv) (u := fun x : X => x.2.val) (.of_forall fun x => x.2.2)
  obtain ⟨U,hU,he⟩ := Filter.mem_comap.mp h
  obtain ⟨N,hN⟩ := eventually_atTop.1 hU
  exact ⟨max N 1,lt_max_of_lt_right zero_lt_one,fun L hL y hy =>
    he (a := (L,⟨y,hy⟩)) (hN L ((le_max_left ..).trans hL.le))⟩

def pure (E : Profile n) (R : Phase Q n → ℝ) (L : ℝ) (y : Param Q n) (t z : ℝ) :=
  L*(R ((y.1,t),E.val y.2.1 L t,z)-R ((y.1,t),0,z))

theorem agreement (he : D.L.field = W A G R ∘ G.weights.pull amplitudes)
    (hi : D.L.input = Layer.Weights.start initial) {L : ℝ} {y : Param Q n} {z : ℝ → ℝ}
    (h : D.Endpoint (↑(G.s*L)) ((param A n).toC y)) (hz : z 0 = y.2.2)
    (ht : ∀ t ∈ Time, |z t| ≤ D.L.radius ∧ HasDerivAt z (pure E R L y t (z t)) t ∧
      AnalyticAt ℝ R ((y.1,t),E.val y.2.1 L t,z t) ∧ AnalyticAt ℝ R ((y.1,t),0,z t)) :
    D.endpt (↑(G.s*L),(param A n).toC y) = z 1 := by
  refine h.eq (f := fun t => (z t:ℂ)) ?_ ?_ ?_
  · rw [Layer.Data.input,hi,hz]; rfl
  · intro t
    simpa using (ht t t.2).1
  intro t
  obtain ⟨_,hd,h₁,h₀⟩ := ht t t.2
  change HasDerivAt _ (D.velocity ((↑(G.s*L),(param A n).toC y),((t:ℝ):ℂ),↑(z t))) _
  rw [velocity A G R he L y t _ h₁ h₀]
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt _ hd

end Hilbert16.Interior.Links
