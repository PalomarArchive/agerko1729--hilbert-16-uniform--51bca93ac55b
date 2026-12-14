module

public import Hilbert16.Flags.StrongRebase

@[expose] public section

/-! Substitution of a bounded transfer germ for an independent input. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type*} {Y E : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {bg : Fin (n+1) → Y → ℂ} {y : Y}

lemma StrongValue.sub {F G : Point n Y → ℂ} {g u : Y → ℂ}
    (hf : L.StrongValue bg y F g) (hg : L.StrongValue bg y G u) :
    L.StrongValue bg y (F-G) (g-u) := by
  let T := fun x (i : Bool) => if i then G x else F x
  let t := fun x (i : Bool) => if i then u x else g x
  have ht : ∀ i, L.StrongValue bg y (fun w => T w i) (fun w => t w i) := by
    rintro (_|_)
    · exact hf
    exact hg
  let P := (ContinuousLinearMap.proj false : (Bool → ℂ) →L[ℂ] ℂ) - ContinuousLinearMap.proj true
  exact StrongValue.operation ht (P.analyticAt _)

variable [NormedAddCommGroup E] [NormedSpace ℂ E]
  {U V : Point n Y → E} {u v : Y → E}

lemma StrongMap.sub (hf : L.StrongMap bg y U u) (hg : L.StrongMap bg y V v) :
    L.StrongMap bg y (U-V) (u-v) := by
  intro p
  have h := StrongValue.sub (F := p ∘ U) (g := p ∘ u) (G := p ∘ V) (u := p ∘ v) (hf p) (hg p)
  exact GermValue.congr h (Eventually.of_forall fun _ => (map_sub p _ _).symm)
    (Eventually.of_forall fun _ => (map_sub p _ _).symm)

variable [IsScalarTower ℝ ℂ Y] [CompleteSpace Y]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
  {b : E}

theorem StrongMap.assign (hf : L.StrongMap bg y U u) (hb : u y = b)
    {F : Point n (Y × E) → ℂ} {g : Y × E → ℂ} (hg : L.StrongValue (liftBG bg E) (y,b) F g) :
    L.StrongValue bg y (F ∘ insertArg U) (g ∘ graphArg u) := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  let H := fun x : Point n (Y × E) => x.2.2 - U (below x)
  let h := fun x : Y × E => x.2 - u x.1
  have ha : L.StrongMap (liftBG bg E) (y,b) (fun x => x.2.2) Prod.snd :=
    fun p => StrongValue.ordinary ((p.analyticAt _).comp analyticAt_snd)
  have hh : L.StrongMap (liftBG bg E) (y,b) H h :=
    ha.sub (hf.rebase (x := (y,b)) analyticAt_fst analyticAt_fst rfl rfl)
  have hd : (fderiv ℂ (fun t => h (y,t)) b).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.refl ℂ E,?_⟩
    exact ((hasFDerivAt_id (𝕜 := ℂ) b).sub_const (u y)).fderiv.symm
  obtain ⟨s,hs,he⟩ := hh.solve_shifted (by simp [h,hb]) hd
  have hc := (analytic_shiftOrd (y,(0 : Point n Y))).continuousAt.tendsto
  simp only [shiftOrd,Prod.snd_zero,add_zero] at hc
  refine GermValue.congr (hs hg) ?_ ?_
  · filter_upwards [he] with x hx
    exact congrArg (fun z => F (append (shiftPoint x,z))) (sub_eq_zero.mp hx)
  filter_upwards [hc.eventually s.solves_center] with x hx
  exact congrArg (fun z => g (shiftOrd x,z)) (sub_eq_zero.mp hx)

end Hilbert16.Flags.Layout

