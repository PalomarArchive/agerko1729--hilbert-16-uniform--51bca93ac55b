module

public import Hilbert16.Flags.StrongInput

@[expose] public section

/-! A root chosen on a fixed neighborhood commutes with all small input displacements. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type*} {Y E : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  {b : E} {bg : Fin (n+1) → Y → ℂ} {y : Y}
  {F : Point n (Y × E) → E} {g : Y × E → E}

def Solution.Strong (s : L.Solution bg y b F g) :=
  ∀ {H h}, L.StrongValue (liftBG bg E) (y,b) H h →
    L.StrongValue bg y (H ∘ insertArg s.value) (h ∘ graphArg s.center)

variable [IsScalarTower ℝ ℂ Y] [IsScalarTower ℝ ℂ E]

lemma Solution.Strong.presented {s : L.Solution bg y b F g} (hs : s.Strong) :
    L.StrongMap bg y s.value s.center :=
  fun p => hs (StrongValue.ordinary ((p.analyticAt _).comp analyticAt_snd))

variable [CompleteSpace Y] [FiniteDimensional ℂ E]

omit [IsScalarTower ℝ ℂ Y] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E] in
def Solution.replace (s : L.Solution bg y b F g) (u : Point n Y → E) (he : s.value =ᶠ[L.ambient bg y] u) :
    L.Solution bg y b F g where
  value := u
  center := s.center
  limit := s.limit.congr' he
  base := s.base
  analytic := s.analytic
  unique := by
    filter_upwards [s.unique,(L.ambient_below bg y b).eventually he] with x hx hu
    rw [← hu]; exact hx
  central := s.central
  eval {H h} hh := (s.eval hh).congr (he.mono fun x hx => congrArg (fun v => H (append (x,v))) hx) .rfl

omit [IsScalarTower ℝ ℂ Y] [IsScalarTower ℝ ℂ E] [NormedSpace ℝ Y] [NormedSpace ℝ E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] in
lemma unshift_eventual {P : Point n Y → Prop}
    (h : ∀ᶠ x in L.ambient (liftBG bg (Point n Y)) (y,0), P (shiftPoint x)) :
    ∀ᶠ x in L.ambient bg y, P x := by
  have ha : AnalyticAt ℂ (fun t : Y => (t,(0 : Point n Y))) y := analyticAt_id.prod analyticAt_const
  filter_upwards [(L.ambient_map (liftBG bg (Point n Y)) ha).eventually h] with w hw
  change P (w+0) at hw
  rwa [add_zero] at hw

theorem StrongMap.solve_shifted (hf : L.StrongMap (liftBG bg E) (y,b) F g) (hz : g (y,b) = 0)
    (hd : (fderiv ℂ (fun t => g (y,t)) b).IsInvertible) :
    ∃ s : L.Solution bg y b F g, s.Strong ∧
      ∀ᶠ x in L.ambient (liftBG bg (Point n Y)) (y,0), F (insertArg s.value (shiftPoint x)) = 0 := by
  classical
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  obtain ⟨v⟩ := hf.germ.solve hz hd
  obtain ⟨w⟩ := hf.input.solve (by simpa only [comp_apply,inputOrd_at] using hz)
    (by simpa only [comp_apply,inputOrd_at] using hd)
  let k := L.ambient (liftBG bg (Point n Y)) (y,0)
  have hu : ∀ᶠ p in k ×ˢ 𝓝 b, F (append (shiftPoint p.1,p.2)) = 0 ↔ w.value p.1 = p.2 :=
    (L.ambient_append _ _ b).eventually w.unique
  obtain ⟨U,hU,V,hV,h⟩ := mem_prod_iff.mp hu
  let u (x : Point n Y) := Classical.epsilon (fun t => t ∈ V ∧ F (append (x,t)) = 0)
  have he : w.value =ᶠ[k] u ∘ shiftPoint := by
    filter_upwards [hU,w.limit.eventually hV,w.solves] with x hx hm hs
    have hb : u (shiftPoint x) ∈ V ∧ F (append (shiftPoint x,u (shiftPoint x))) = 0 :=
      (Classical.epsilon_spec (show ∃ t ∈ V, F (append (shiftPoint x,t)) = 0 from ⟨w.value x,hm,hs⟩))
    exact (h (a := (x,u (shiftPoint x))) ⟨hx,hb.1⟩).mp hb.2
  have hq : ∀ᶠ x in L.ambient bg y, ∀ t ∈ V, F (append (x,t)) = 0 ↔ u x = t := by
    apply unshift_eventual
    filter_upwards [hU,he] with x hx he t ht
    rw [← show w.value x = u (shiftPoint x) from he]
    exact h (a := (x,t)) ⟨hx,ht⟩
  have hv : v.value =ᶠ[L.ambient bg y] u := by
    filter_upwards [hq,v.limit.eventually hV,v.solves] with x hx hm hs
    exact ((hx _ hm).mp hs).symm
  have hc : w.center =ᶠ[𝓝 (y,0)] v.center ∘ shiftOrd := by
    have ht := (analytic_shiftOrd (y,(0 : Point n Y))).continuousAt.tendsto
    simp only [shiftOrd,Prod.snd_zero,add_zero] at ht
    have hh := w.analytic.continuousAt.tendsto
    rw [w.base] at hh
    filter_upwards [(ht.prodMk_nhds hh).eventually v.central,w.solves_center] with x hx hs
    exact (hx.mp hs).symm
  have hs : ∀ᶠ x in k, F (insertArg u (shiftPoint x)) = 0 := by
    filter_upwards [he,w.solves] with x hx hs
    change F (append (shiftPoint x,u (shiftPoint x))) = 0
    rw [← show w.value x = u (shiftPoint x) from hx]
    exact hs
  refine ⟨v.replace u hv,fun {H h} hh => ?_,hs⟩
  refine (w.eval hh.input).congr ?_ ?_
  · exact he.mono fun x hx => congrArg (fun t => H (append (shiftPoint x,t))) hx
  exact hc.mono fun x hx => congrArg (fun t => h (shiftOrd x,t)) hx

theorem StrongMap.solve (hf : L.StrongMap (liftBG bg E) (y,b) F g) (hz : g (y,b) = 0)
    (hd : (fderiv ℂ (fun t => g (y,t)) b).IsInvertible) :
    ∃ s : L.Solution bg y b F g, s.Strong := by
  obtain ⟨s,hs,_⟩ := hf.solve_shifted hz hd
  exact ⟨s,hs⟩

end Hilbert16.Flags.Layout



