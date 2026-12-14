module

public import Hilbert16.Flags.UniformAction

@[expose] public section

/-! Substitution of actual bounded shifts, including those obtained
by cancellation of signed terms on the linked backgrounds. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type*} {Y E : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [LocallyCompactSpace Y]
  {bg : Fin (n+1) → Y → ℂ} {y : Y}

lemma TraceValue.sub {F G : Point n Y → ℂ} {g u : Y → ℂ}
    (hf : L.TraceValue bg y F g) (hg : L.TraceValue bg y G u) :
    L.TraceValue bg y (F-G) (g-u) := by
  let T := fun x (i : Bool) => if i then G x else F x
  let t := fun x (i : Bool) => if i then u x else g x
  have ht : ∀ i, L.TraceValue bg y (fun w => T w i) (fun w => t w i) := by
    rintro (_|_)
    · exact hf
    exact hg
  let P := (ContinuousLinearMap.proj false : (Bool → ℂ) →L[ℂ] ℂ) - ContinuousLinearMap.proj true
  exact TraceValue.operation ht (P.analyticAt _)

variable [NormedAddCommGroup E] [NormedSpace ℂ E]
  {U V : Point n Y → E} {u v : Y → E}

lemma TraceMap.sub (hf : L.TraceMap bg y U u) (hg : L.TraceMap bg y V v) :
    L.TraceMap bg y (U-V) (u-v) := by
  intro p
  have h := TraceValue.sub (F := p ∘ U) (g := p ∘ u) (G := p ∘ V) (u := p ∘ v) (hf p) (hg p)
  exact TraceValue.congr h (Eventually.of_forall fun _ => (map_sub p _ _).symm)
    (Eventually.of_forall fun _ => (map_sub p _ _).symm)

lemma TraceValue.add {F G : Point n Y → ℂ} {g u : Y → ℂ}
    (hf : L.TraceValue bg y F g) (hg : L.TraceValue bg y G u) :
    L.TraceValue bg y (F+G) (g+u) := by
  let T := fun x (i : Bool) => if i then G x else F x
  let t := fun x (i : Bool) => if i then u x else g x
  have ht : ∀ i, L.TraceValue bg y (fun w => T w i) (fun w => t w i) := by
    rintro (_|_)
    · exact hf
    exact hg
  let P := (ContinuousLinearMap.proj false : (Bool → ℂ) →L[ℂ] ℂ) + ContinuousLinearMap.proj true
  exact TraceValue.operation ht (P.analyticAt _)

lemma TraceMap.add (hf : L.TraceMap bg y U u) (hg : L.TraceMap bg y V v) :
    L.TraceMap bg y (U+V) (u+v) := by
  intro p
  have h := TraceValue.add (F := p ∘ U) (g := p ∘ u) (G := p ∘ V) (u := p ∘ v) (hf p) (hg p)
  exact TraceValue.congr h (Eventually.of_forall fun _ => (map_add p _ _).symm)
    (Eventually.of_forall fun _ => (map_add p _ _).symm)

variable [IsScalarTower ℝ ℂ Y] [CompleteSpace Y]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
  {b : E}

theorem TraceMap.assign (hf : L.TraceMap bg y U u) (hb : u y = b)
    {F : Point n (Y × E) → ℂ} {g : Y × E → ℂ} (hg : L.TraceValue (liftBG bg E) (y,b) F g) :
    L.TraceValue bg y (F ∘ insertArg U) (g ∘ graphArg u) := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  let H := fun x : Point n (Y × E) => x.2.2 - U (below x)
  let h := fun x : Y × E => x.2 - u x.1
  have ha : L.TraceMap (liftBG bg E) (y,b) (fun x => x.2.2) Prod.snd :=
    fun p => TraceValue.ordinary ((p.analyticAt _).comp analyticAt_snd)
  have hh : L.TraceMap (liftBG bg E) (y,b) H h :=
    ha.sub (hf.pull (x := (y,b)) (r := Prod.fst) analyticAt_fst)
  have hd : (fderiv ℂ (fun t => h (y,t)) b).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.refl ℂ E,?_⟩
    exact ((hasFDerivAt_id (𝕜 := ℂ) b).sub_const (u y)).fderiv.symm
  obtain ⟨s⟩ := hh.solve (by simp [h,hb]) hd
  refine (s.eval hg).congr ?_ ?_
  · filter_upwards [s.solves] with x hx
    exact congrArg (fun z => F (append (x,z))) (sub_eq_zero.mp hx)
  filter_upwards [s.solves_center] with x hx
  exact congrArg (fun z => g (x,z)) (sub_eq_zero.mp hx)

end Hilbert16.Flags.Layout

