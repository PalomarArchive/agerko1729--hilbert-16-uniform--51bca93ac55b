module

public import Hilbert16.Flags.SolveTransform

@[expose] public section

/-! Eliminate successive blocks after preconditioning the Jacobian to the identity. -/

noncomputable section
open Function Filter Set Topology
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
theorem Solvable.blocks [LocallyCompactSpace E] (he : L.Solvable E) (hz : L.Solvable Z) :
    L.Solvable (E × Z) := by
  rintro Y _ _ _ _ _ bg y ⟨a,b⟩ F g hf h0 hd
  let r := fun w : (Y × E) × Z => (w.1.1,w.1.2,w.2)
  let t := fun w : Y × (E × Z) => ((w.1,w.2.1),w.2.2)
  have hr : AnalyticAt ℂ r ((y,a),b) := (analyticAt_fst.comp analyticAt_fst).prod
    ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)
  have ht : AnalyticAt ℂ t (y,a,b) :=
    (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)).prod (analyticAt_snd.comp analyticAt_snd)
  let G := F ∘ Prod.map id r
  let k := g ∘ r
  let c := liftBG bg E
  have hc : L.GermMap (liftBG c Z) ((y,a),b) G k := hf.pull (r := r) (x := ((y,a),b)) hr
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
  have hH : L.GermMap c (y,a) H h := v.evalMap (hc.map P)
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
  · have ha := L.ambient_map (liftBG c Z) ht
    have hb := (L.ambient_below c (y,a) b).comp ha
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


