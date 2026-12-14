module

public import Hilbert16.Flags.TraceSolution

@[expose] public section

/-! Linear changes of variables and equations for a regular implicit system. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type*} {Y E Z : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n)

def TraceSolvable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] :=
  ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    [CompleteSpace Y] [LocallyCompactSpace Y] {bg : Fin (n+1) → Y → ℂ} {y : Y} {b : E}
    {F : Point n (Y × E) → E} {g : Y × E → E},
    L.TraceMap (liftBG bg E) (y,b) F g → g (y,b) = 0 →
      HasFDerivAt (fun t => g (y,t)) (ContinuousLinearMap.id ℂ E) b → Nonempty (L.TraceSolution bg y b F g)

lemma traceSolvable_scalar : L.TraceSolvable ℂ := by
  intro Y _ _ _ _ _ _ bg y b F g h hz hd
  exact h.scalar.solve hz (by rw [hd.hasDerivAt.deriv]; exact one_ne_zero)

variable [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [CompleteSpace E]

lemma traceSolvable_subsingleton [Subsingleton E] : L.TraceSolvable E := by
  intro Y _ _ _ _ _ _ bg y b F g _ _ _
  refine ⟨⟨fun _ => b,fun _ => b,tendsto_const_nhds,rfl,analyticAt_const,?_,?_,?_⟩⟩
  · exact Eventually.of_forall fun _ => iff_of_true (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  · exact Eventually.of_forall fun _ => iff_of_true (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  intro H h hu
  exact hu.pull (r := fun u : Y => (u,b)) (analyticAt_id.prod analyticAt_const)

variable {L} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [NormedSpace ℝ Z] [IsScalarTower ℝ ℂ Z]
  [CompleteSpace Z] [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
  [CompleteSpace Y] [LocallyCompactSpace Y] {bg : Fin (n+1) → Y → ℂ} {y : Y} {b : E}
  {F : Point n (Y × E) → E} {g : Y × E → E}

theorem TraceSolvable.transform (h : L.TraceSolvable Z) (P : Z ≃L[ℂ] E) (Q : E ≃L[ℂ] Z)
    (hf : L.TraceMap (liftBG bg E) (y,b) F g) (hz : g (y,b) = 0)
    (hd : HasFDerivAt (fun t => Q (g (y,P t))) (ContinuousLinearMap.id ℂ Z) (P.symm b)) :
    Nonempty (L.TraceSolution bg y b F g) := by
  let r := fun x : Y × Z => (x.1,P x.2)
  let t := fun x : Y × E => (x.1,P.symm x.2)
  have hr : AnalyticAt ℂ r (y,P.symm b) := analyticAt_fst.prod ((P.analyticAt _).comp analyticAt_snd)
  have ht : AnalyticAt ℂ t (y,b) := analyticAt_fst.prod ((P.symm.analyticAt _).comp analyticAt_snd)
  have he : r (y,P.symm b) = (y,b) := by simp [r]
  let G := Q ∘ F ∘ Prod.map id r
  let u := Q ∘ g ∘ r
  have hg : L.TraceMap (liftBG bg Z) (y,P.symm b) G u := by
    rw [← he] at hf
    exact (hf.pull hr).map Q.toContinuousLinearMap
  have hu : u (y,P.symm b) = 0 := by simp [u,he,hz]
  obtain ⟨v⟩ := h hg hu hd
  refine ⟨⟨P ∘ v.value,P ∘ v.center,?_,?_,(P.analyticAt _).comp v.analytic,?_,?_,?_⟩⟩
  · simpa using P.continuous.continuousAt.tendsto.comp v.limit
  · simp [v.base]
  · have hh := (L.interiorFilter_map (liftBG bg Z) ht).eventually v.unique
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

theorem TraceSolvable.equiv (h : L.TraceSolvable Z) (P : Z ≃L[ℂ] E) : L.TraceSolvable E := by
  intro Y _ _ _ _ _ _ bg y b F g hf hz hd
  apply h.transform P P.symm hf hz
  have hv : HasFDerivAt (fun t => g (y,t)) (ContinuousLinearMap.id ℂ E) (P (P.symm b)) := by rwa [P.apply_symm_apply]
  have hu := P.symm.hasFDerivAt.comp (P.symm b) (hv.comp _ P.hasFDerivAt)
  have he : P.symm.toContinuousLinearMap ∘L (ContinuousLinearMap.id ℂ E ∘L P.toContinuousLinearMap) =
      ContinuousLinearMap.id ℂ Z := by ext; simp
  rw [he] at hu
  exact hu

end Hilbert16.Flags.Layout

namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type*} {E Z : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] [NormedSpace ℝ Z] [IsScalarTower ℝ ℂ Z] [CompleteSpace Z]

omit [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedSpace ℂ Z] [NormedSpace ℝ Z] [IsScalarTower ℝ ℂ Z] [CompleteSpace Z] in
private lemma block_iff {f : E × Z → E × Z} {k : E → Z} {s t : E} {z : Z}
    (h : (f (t,k t)).1 = 0 ↔ s = t) (g : (f (t,z)).2 = 0 ↔ k t = z) :
    f (t,z) = 0 ↔ (s,k s) = (t,z) := by
  constructor
  · intro he
    have hz := g.mp (congrArg Prod.snd he)
    have ht : s = t := by apply h.mp; rw [hz,he]; rfl
    rw [ht,hz]
  intro he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  exact Prod.ext (h.mpr rfl) (g.mpr rfl)

set_option maxHeartbeats 1250000 in
theorem TraceSolvable.blocks [LocallyCompactSpace E] (he : L.TraceSolvable E) (hz : L.TraceSolvable Z) :
    L.TraceSolvable (E × Z) := by
  rintro Y _ _ _ _ _ _ bg y ⟨a,b⟩ F g hf h0 hd
  let r := fun w : (Y × E) × Z => (w.1.1,w.1.2,w.2)
  let t := fun w : Y × (E × Z) => ((w.1,w.2.1),w.2.2)
  have hr : AnalyticAt ℂ r ((y,a),b) := (analyticAt_fst.comp analyticAt_fst).prod
    ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)
  have ht : AnalyticAt ℂ t (y,a,b) :=
    (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)).prod (analyticAt_snd.comp analyticAt_snd)
  let G := F ∘ Prod.map id r
  let k := g ∘ r
  let c := liftBG bg E
  have hc : L.TraceMap (liftBG c Z) ((y,a),b) G k := hf.pull (r := r) (x := ((y,a),b)) hr
  let P := ContinuousLinearMap.fst ℂ E Z
  let Q := ContinuousLinearMap.snd ℂ E Z
  have hh : HasFDerivAt (fun w => Q (k ((y,a),w))) (ContinuousLinearMap.id ℂ Z) b := by
    have h := Q.hasFDerivAt.comp b (hd.comp b (hasFDerivAt_prodMk_right a b))
    have he : Q ∘L (ContinuousLinearMap.id ℂ (E × Z) ∘L ContinuousLinearMap.inr ℂ E Z) =
        ContinuousLinearMap.id ℂ Z := rfl
    rw [he] at h
    exact h
  obtain ⟨v⟩ := hz (hc.map Q) (congrArg Prod.snd h0) hh
  let H := P ∘ G ∘ insertArg v.value
  let h := P ∘ k ∘ graphArg v.center
  have hH : L.TraceMap c (y,a) H h := v.evalMap (hc.map P)
  have h₀ : h (y,a) = 0 := by
    change (g (y,a,v.center (y,a))).1 = 0
    rw [v.base,h0]; rfl
  have h₁ : HasFDerivAt (fun u => h (y,u)) (ContinuousLinearMap.id ℂ E) a := by
    let z := fun u => v.center (y,u)
    have ha : AnalyticAt ℂ z a := v.analytic.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    have hv := (hasFDerivAt_id (𝕜 := ℂ) a).prodMk ha.differentiableAt.hasFDerivAt
    have hd' : HasFDerivAt (fun t => g (y,t)) (ContinuousLinearMap.id ℂ (E × Z)) (a,z a) := by
      rwa [show z a = b from v.base]
    have hj := P.hasFDerivAt.comp a (HasFDerivAt.comp (f := fun u => (u,z u)) a hd' hv)
    have he : P ∘L (ContinuousLinearMap.id ℂ (E × Z) ∘L ((ContinuousLinearMap.id ℂ E).prod (fderiv ℂ z a))) =
        ContinuousLinearMap.id ℂ E := rfl
    rw [he] at hj
    exact hj
  obtain ⟨u⟩ := he hH h₀ h₁
  let sol := fun w => (u.value w,v.value (insertArg u.value w))
  let base := fun w => (u.center w,v.center (graphArg u.center w))
  have hw : graphArg u.center y = (y,a) := by simp [graphArg,u.base]
  have hg : AnalyticAt ℂ (graphArg u.center) y := analyticAt_id.prod u.analytic
  refine ⟨⟨sol,base,u.limit.prodMk_nhds (v.limit.comp u.lift),?_,
    u.analytic.prod (v.analytic.comp_of_eq hg hw),?_,?_,?_⟩⟩
  · simp [base,hw,u.base,v.base]
  · have ha := L.interiorFilter_map (liftBG c Z) ht
    have hb := (L.interiorFilter_below c (y,a) b).comp ha
    filter_upwards [ha.eventually v.unique,hb.eventually u.unique] with w hv hu
    exact block_iff (f := fun p => F (w.1,w.2.1,p)) (k := fun t => v.value (w.1,w.2.1,t))
      (s := u.value (below w)) (t := w.2.2.1) (z := w.2.2.2) hu hv
  · have ha := ht.continuousAt.tendsto
    have hb := continuous_fst.continuousAt.tendsto.comp ha
    filter_upwards [ha.eventually v.central,hb.eventually u.central] with w hv hu
    exact block_iff (f := fun p => g (w.1,p)) (k := fun t => v.center (w.1,t))
      (s := u.center w.1) (t := w.2.1) (z := w.2.2) hu hv
  intro F f hf
  exact u.eval (v.eval (hf.pull (r := r) (x := ((y,a),b)) hr))

end Hilbert16.Flags.Layout


namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type*} {Y E : Type} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)

lemma traceSolvable_fin (d : ℕ) : L.TraceSolvable (Fin d → ℂ) := by
  induction d with
  | zero => exact L.traceSolvable_subsingleton
  | succ d ih =>
    let P : ((Fin d → ℂ) × ℂ) ≃L[ℂ] (Fin (d+1) → ℂ) := (LinearEquiv.ofFinrankEq ((Fin d → ℂ) × ℂ) (Fin (d+1) → ℂ)
      (show Module.finrank ℂ _ = _ by simp [Module.finrank_prod])).toContinuousLinearEquiv
    have H : L.TraceSolvable ((Fin d → ℂ) × ℂ) := ih.blocks L.traceSolvable_scalar
    intro Y _ _ _ _ _ _ bg y b F g hf hz hd
    exact H.equiv P hf hz hd

variable [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

lemma traceSolvable_finite [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] : L.TraceSolvable E := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  intro Y _ _ _ _ _ _ bg y b F g hf hz hd
  exact TraceSolvable.equiv (L.traceSolvable_fin (Module.finrank ℂ E)) (coordinates (E := E)).symm hf hz hd

variable {L} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {bg : Fin (n+1) → Y → ℂ} {y : Y} {F : Point n Y → E} {g : Y → E}
  (h : L.TraceMap bg y F g)
include h

theorem TraceMap.analytic : AnalyticAt ℂ g y := by
  let P := coordinates (E := E)
  have ha : AnalyticAt ℂ (P ∘ g) y := AnalyticAt.pi fun i =>
    ((h.map P.toContinuousLinearMap) (ContinuousLinearMap.proj i)).analytic
  have he : P.symm ∘ P ∘ g = g := funext fun _ => P.symm_apply_apply _
  rw [← he]
  exact (P.symm.analyticAt _).comp ha

theorem TraceMap.limit : Tendsto F (L.interiorFilter bg y) (𝓝 (g y)) := by
  let P := coordinates (E := E)
  have ha : Tendsto (P ∘ F) (L.interiorFilter bg y) (𝓝 (P (g y))) := tendsto_pi_nhds.mpr fun i =>
    ((h.map P.toContinuousLinearMap) (ContinuousLinearMap.proj i)).limit
  have he : P.symm ∘ P ∘ F = F := funext fun _ => P.symm_apply_apply _
  simpa only [he,ContinuousLinearEquiv.symm_apply_apply] using P.symm.continuous.continuousAt.tendsto.comp ha

omit h
variable [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] [LocallyCompactSpace Y] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  {b : E} {F : Point n (Y × E) → E} {g : Y × E → E}

theorem TraceMap.solve (hf : L.TraceMap (liftBG bg E) (y,b) F g) (hz : g (y,b) = 0)
    (hd : (fderiv ℂ (fun t => g (y,t)) b).IsInvertible) : Nonempty (L.TraceSolution bg y b F g) := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  obtain ⟨D,hD⟩ := hd
  let P := ContinuousLinearEquiv.refl ℂ E
  apply TraceSolvable.transform (L.traceSolvable_finite (E := E)) P D.symm hf hz
  have ha : AnalyticAt ℂ (fun t => g (y,t)) b := hf.analytic.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hu := D.symm.hasFDerivAt.comp b ha.differentiableAt.hasFDerivAt
  have he : D.symm.toContinuousLinearMap ∘L D.toContinuousLinearMap = ContinuousLinearMap.id ℂ E := by ext; simp
  rw [← hD,he] at hu
  exact hu

end Hilbert16.Flags.Layout


