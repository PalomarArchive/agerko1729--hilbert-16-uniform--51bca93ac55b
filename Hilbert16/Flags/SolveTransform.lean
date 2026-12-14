module

public import Hilbert16.Flags.GermSolution

@[expose] public section

/-! Linear changes of variables and equations for a regular implicit system. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type*} {Y E Z : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n)

def Solvable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] :=
  ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    [CompleteSpace Y] {bg : Fin (n+1) → Y → ℂ} {y : Y} {b : E}
    {F : Point n (Y × E) → E} {g : Y × E → E},
    L.GermMap (liftBG bg E) (y,b) F g → g (y,b) = 0 →
      HasFDerivAt (fun t => g (y,t)) (ContinuousLinearMap.id ℂ E) b → Nonempty (L.Solution bg y b F g)

lemma solvable_scalar : L.Solvable ℂ := by
  intro Y _ _ _ _ _ bg y b F g h hz hd
  exact h.scalar.solve hz (by rw [hd.hasDerivAt.deriv]; exact one_ne_zero)

variable [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [CompleteSpace E]

lemma solvable_subsingleton [Subsingleton E] : L.Solvable E := by
  intro Y _ _ _ _ _ bg y b F g _ _ _
  refine ⟨⟨fun _ => b,fun _ => b,tendsto_const_nhds,rfl,analyticAt_const,?_,?_,?_⟩⟩
  · exact Eventually.of_forall fun _ => iff_of_true (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  · exact Eventually.of_forall fun _ => iff_of_true (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  intro H h hu
  exact hu.pull (r := fun u : Y => (u,b)) (analyticAt_id.prod analyticAt_const)

variable {L} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [NormedSpace ℝ Z] [IsScalarTower ℝ ℂ Z]
  [CompleteSpace Z] [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
  [CompleteSpace Y] {bg : Fin (n+1) → Y → ℂ} {y : Y} {b : E}
  {F : Point n (Y × E) → E} {g : Y × E → E}

theorem Solvable.transform (h : L.Solvable Z) (P : Z ≃L[ℂ] E) (Q : E ≃L[ℂ] Z)
    (hf : L.GermMap (liftBG bg E) (y,b) F g) (hz : g (y,b) = 0)
    (hd : HasFDerivAt (fun t => Q (g (y,P t))) (ContinuousLinearMap.id ℂ Z) (P.symm b)) :
    Nonempty (L.Solution bg y b F g) := by
  let r := fun x : Y × Z => (x.1,P x.2)
  let t := fun x : Y × E => (x.1,P.symm x.2)
  have hr : AnalyticAt ℂ r (y,P.symm b) := analyticAt_fst.prod ((P.analyticAt _).comp analyticAt_snd)
  have ht : AnalyticAt ℂ t (y,b) := analyticAt_fst.prod ((P.symm.analyticAt _).comp analyticAt_snd)
  have he : r (y,P.symm b) = (y,b) := by simp [r]
  let G := Q ∘ F ∘ Prod.map id r
  let u := Q ∘ g ∘ r
  have hg : L.GermMap (liftBG bg Z) (y,P.symm b) G u := by
    rw [← he] at hf
    exact (hf.pull hr).map Q.toContinuousLinearMap
  have hu : u (y,P.symm b) = 0 := by simp [u,he,hz]
  obtain ⟨v⟩ := h hg hu hd
  refine ⟨⟨P ∘ v.value,P ∘ v.center,?_,?_,(P.analyticAt _).comp v.analytic,?_,?_,?_⟩⟩
  · simpa using P.continuous.continuousAt.tendsto.comp v.limit
  · simp [v.base]
  · have hh := (L.ambient_map (liftBG bg Z) ht).eventually v.unique
    filter_upwards [hh] with x hx
    change Q (F (x.1,x.2.1,P (P.symm x.2.2))) = 0 ↔ v.value (below x) = P.symm x.2.2 at hx
    rw [P.apply_symm_apply,Q.map_eq_zero_iff] at hx
    exact hx.trans P.eq_symm_apply
  · filter_upwards [ht.continuousAt.tendsto.eventually v.central] with x hx
    change Q (g (x.1,P (P.symm x.2))) = 0 ↔ v.center x.1 = P.symm x.2 at hx
    rw [P.apply_symm_apply,Q.map_eq_zero_iff] at hx
    exact hx.trans P.eq_symm_apply
  intro H k hu
  rw [← he] at hu
  exact v.eval (hu.pull hr)

theorem Solvable.equiv (h : L.Solvable Z) (P : Z ≃L[ℂ] E) : L.Solvable E := by
  intro Y _ _ _ _ _ bg y b F g hf hz hd
  apply h.transform P P.symm hf hz
  have hv : HasFDerivAt (fun t => g (y,t)) (ContinuousLinearMap.id ℂ E) (P (P.symm b)) := by rwa [P.apply_symm_apply]
  have hu := P.symm.hasFDerivAt.comp (P.symm b) (hv.comp _ P.hasFDerivAt)
  have he : P.symm.toContinuousLinearMap ∘L (ContinuousLinearMap.id ℂ E ∘L P.toContinuousLinearMap) =
      ContinuousLinearMap.id ℂ Z := by ext; simp
  rw [he] at hu
  exact hu

end Hilbert16.Flags.Layout

