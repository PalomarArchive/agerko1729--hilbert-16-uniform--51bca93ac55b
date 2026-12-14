module

public import Hilbert16.Flags.Extensible

@[expose] public section

/-! # Analytic operations on transfer stages stable under enlargement of the scale list -/

noncomputable section
open Set Function Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {Y E : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

def UniformMap (L : Layout f l n) (y : Y) (F : Point n Y → E) (g : Y → E) :=
  ∀ p : E →L[ℂ] ℂ, L.UniformAction y (p ∘ F) (p ∘ g)

variable {L : Layout f l n} {y : Y} {F G : Point n Y → ℂ} {g u : Y → ℂ}

theorem UniformMap.scalar (h : L.UniformMap y F g) : L.UniformAction y F g :=
  h (ContinuousLinearMap.id ℂ ℂ)

variable [IsScalarTower ℝ ℂ Y]
theorem UniformAction.ordinary (h : AnalyticAt ℂ g y) : L.UniformAction y (g ∘ Prod.snd) g := by
  intro β m _ a q H R hR X _ _ _ _ _ c x hc
  exact JetDisplaced.ordinary (h.comp_of_eq (analyticAt_snd (p := (x,y))) rfl)

variable [ProperSpace Y]

omit [IsScalarTower ℝ ℂ Y] in
theorem UniformAction.toMap (h : L.UniformAction y F g) : L.UniformMap y F g := by
  intro p β m _ a q H R hR X _ _ _ _ _ c x hc
  exact (h R hR hc).toMap p

omit [IsScalarTower ℝ ℂ Y] in
theorem UniformAction.add (h : L.UniformAction y F g) (k : L.UniformAction y G u) :
    L.UniformAction y (F+G) (g+u) := by
  intro β m _ a q H R hR X _ _ _ _ _ c x hc
  exact (h R hR hc).add (k R hR hc)

variable {U V : Point n Y → E} {v w : Y → E}
omit [IsScalarTower ℝ ℂ Y] in
theorem UniformMap.sub (h : L.UniformMap y U v) (k : L.UniformMap y V w) :
    L.UniformMap y (U-V) (v-w) := by
  intro p β m _ a q H R hR X _ _ _ _ _ c x hc
  have hh : H.JetDisplacedMap (liftBG c Y) (x,y) (U ∘ R.project Prod.snd) (v ∘ Prod.snd) := fun t => h t R hR hc
  have hk : H.JetDisplacedMap (liftBG c Y) (x,y) (V ∘ R.project Prod.snd) (w ∘ Prod.snd) := fun t => k t R hR hc
  exact hh.sub hk p

theorem UniformMap.displaced [l.NeBot] (h : L.UniformMap y U v)
    {bg : Fin (n+1) → Y → ℂ} (ha : ∀ i,L.dep i → AnalyticAt ℂ (bg i) y) :
    L.DisplacedMap bg y U v := fun p => UniformAction.displaced (F:=p ∘ U) (g:= p ∘ v) (h p) ha

theorem UniformMap.jetDisplaced [l.NeBot] (h : L.UniformMap y U v)
    {bg : Fin (n+1) → Y → ℂ} (ha : ∀ i,L.dep i → AnalyticAt ℂ (bg i) y) :
    L.JetDisplacedMap bg y U v := fun p => UniformAction.jetDisplaced (F:=p ∘ U) (g:= p ∘ v) (h p) ha

variable {I : Type} [Fintype I] [DecidableEq I] {T : Point n Y → I → ℂ} {t : Y → I → ℂ}

omit [IsScalarTower ℝ ℂ Y] in
theorem UniformMap.pi (h : ∀ i,L.UniformAction y (fun z => T z i) (fun z => t z i)) :
    L.UniformMap y T t := by
  intro p β m _ a q H R hR X _ _ _ _ _ c x hc
  exact JetDisplacedMap.pi (F := T ∘ R.project Prod.snd) (g := t ∘ Prod.snd) (fun i => h i R hR hc) p

omit [IsScalarTower ℝ ℂ Y] in
theorem UniformAction.operation {u : (I → ℂ) → ℂ} (h : ∀ i,L.UniformAction y (fun z => T z i) (fun z => t z i))
    (ha : AnalyticAt ℂ u (t y)) : L.UniformAction y (u ∘ T) (u ∘ t) := by
  intro β m _ a q H R hR X _ _ _ _ _ c x hc
  exact JetDisplaced.operation (F := T ∘ R.project Prod.snd) (g := t ∘ Prod.snd) (fun i => h i R hR hc) ha

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E] {b : E}
    {F : Point n (Y × E) → ℂ} {g : Y × E → ℂ}

theorem UniformAction.freeze (h : L.UniformAction (y,b) F g) :
    L.UniformAction y (fun x => F (append (x,b))) (fun u => g (u,b)) := by
  intro β m _ a q H R hR X _ _ _ _ _ c x hc
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have hp : AnalyticAt ℂ (fun u : X × Y => (u.2,b)) (x,y) := analyticAt_snd.prod analyticAt_const
  exact h.jetMapped R hR (fun i hi => (hc i hi).comp_of_eq analyticAt_fst rfl) hp rfl

theorem UniformMap.assign (h : L.UniformMap y U v) (hb : v y = b) (k : L.UniformAction (y,b) F g) :
    L.UniformAction y (F ∘ insertArg U) (g ∘ graphArg v) := by
  intro β m _ a q H R hR X _ _ _ _ _ c x hc
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have hh : H.JetDisplacedMap (liftBG c Y) (x,y) (U ∘ R.project Prod.snd) (v ∘ Prod.snd) := fun t => h t R hR hc
  let p := fun z : (X × Y) × E => (z.1.2,z.2)
  have hp : AnalyticAt ℂ p ((x,y),b) := (analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd
  have hd : ∀ i,H.dep i → AnalyticAt ℂ (liftBG (liftBG c Y) E i) ((x,y),b) :=
    fun i hi => (hc i hi).comp_of_eq (analyticAt_fst.comp analyticAt_fst) rfl
  exact hh.assign hb (k.jetMapped R hR hd hp rfl)

end Hilbert16.Flags.Layout
