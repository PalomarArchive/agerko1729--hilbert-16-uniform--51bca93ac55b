module

public import Hilbert16.Flags.Displaced
public import Hilbert16.Flags.Freezing.Blocks

@[expose] public section

/-! The operations of `Displaced` preserve frozen jets. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {Y E I : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  (bg : Fin (n+1) → Y → ℂ) (y : Y)

def JetDisplaced (F : Point n Y → ℂ) (g : Y → ℂ) :=
  L.JetTrace (liftBG bg (Point n Y)) (y,0) (F ∘ shiftPoint) (g ∘ shiftOrd)

variable [NormedAddCommGroup E] [NormedSpace ℂ E]

def JetDisplacedMap (F : Point n Y → E) (g : Y → E) :=
  L.JetTraceMap (liftBG bg (Point n Y)) (y,0) (F ∘ shiftPoint) (g ∘ shiftOrd)

variable {L bg y} {F : Point n Y → ℂ} {g : Y → ℂ}

theorem JetDisplaced.operation [LocallyCompactSpace Y] [Fintype I] [DecidableEq I]
    {F : Point n Y → I → ℂ} {g : Y → I → ℂ} {u : (I → ℂ) → ℂ}
    (h : ∀ i, L.JetDisplaced bg y (fun x => F x i) (fun x => g x i)) (ha : AnalyticAt ℂ u (g y)) :
    L.JetDisplaced bg y (u ∘ F) (u ∘ g) :=
  JetTrace.operation (F := F ∘ shiftPoint) (g := g ∘ shiftOrd) h
    (by simpa [shiftOrd] using ha)

lemma JetDisplacedMap.scalar (h : L.JetDisplacedMap bg y F g) : L.JetDisplaced bg y F g := JetTraceMap.scalar h

lemma JetDisplaced.toMap [LocallyCompactSpace Y] (h : L.JetDisplaced bg y F g) : L.JetDisplacedMap bg y F g := JetTrace.toMap h

lemma JetDisplacedMap.pi [LocallyCompactSpace Y] [Fintype I] [DecidableEq I] {F : Point n Y → I → ℂ} {g : Y → I → ℂ}
    (h : ∀ i, L.JetDisplaced bg y (fun x => F x i) (fun x => g x i)) :
    L.JetDisplacedMap bg y F g := JetTraceMap.pi h

variable [IsScalarTower ℝ ℂ Y]

lemma JetDisplaced.ordinary (hg : AnalyticAt ℂ g y) : L.JetDisplaced bg y (g ∘ Prod.snd) g := by
  have ha : AnalyticAt ℂ (shiftOrd : Y × Point n Y → Y) (y,0) :=
    analyticAt_fst.add (analyticAt_snd.comp analyticAt_snd)
  exact JetTrace.ordinary (hg.comp_of_eq ha (add_zero y))

variable [CompleteSpace Y]

lemma JetDisplaced.germ (h : L.JetDisplaced bg y F g) : L.JetTrace bg y F g := by
  have ha : AnalyticAt ℂ (fun t : Y => (t,(0 : Point n Y))) y := analyticAt_id.prod analyticAt_const
  have hd := JetTrace.pull (r := fun t : Y => (t,(0 : Point n Y))) (x := y) h ha
  refine hd.congr (Eventually.of_forall ?_) (Eventually.of_forall ?_)
  · intro x; exact congrArg F (add_zero x)
  intro u; exact congrArg g (add_zero u)

lemma JetDisplacedMap.germ {F : Point n Y → E} {g : Y → E} (h : L.JetDisplacedMap bg y F g) :
    L.JetTraceMap bg y F g := fun p => JetDisplaced.germ (h p)

theorem JetDisplaced.line [LocallyCompactSpace Y] (h : L.JetDisplaced bg y F g) (v : Point n Y) :
    L.JetDisplaced bg y (fun x => lineDeriv ℂ F x v) (fun t => lineDeriv ℂ g t v.2) := by
  let r := fun t : (Y × Point n Y) × ℂ => (t.1.1,t.1.2 + t.2 • v)
  have hr : AnalyticAt ℂ r ((y,0),0) := (analyticAt_fst.comp analyticAt_fst).prod
    ((analyticAt_snd.comp analyticAt_fst).add (analyticAt_snd.smul analyticAt_const))
  have he : r ((y,0),0) = (y,0) := by simp [r]
  unfold JetDisplaced at h
  rw [← he] at h
  have hp := h.pull hr
  change L.JetTrace (liftBG (liftBG bg (Point n Y)) ℂ) _ _ _ at hp
  refine hp.derivative.congr (Eventually.of_forall ?_) (Eventually.of_forall ?_)
  · intro x
    unfold lineDeriv
    apply congrArg (fun k : ℂ → ℂ => deriv k 0)
    funext t
    exact congrArg F (add_assoc (below x) x.2.2 (t • v)).symm
  intro x
  unfold lineDeriv
  apply congrArg (fun k : ℂ → ℂ => deriv k 0)
  funext t
  exact congrArg g (add_assoc x.1 x.2.2 (t • v.2)).symm

omit [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] in
theorem JetDisplaced.analytic [LocallyCompactSpace Y] (h : L.JetDisplaced bg y F g) :
    ∀ᶠ x in L.interiorFilter bg y, AnalyticAt ℂ F x := by
  obtain ⟨D,hd,he,_⟩ := h
  have ht := L.interiorFilter_append bg y (0 : Point n Y)
  filter_upwards [nested_eventual (ht.eventually hd.core.at_base.2.1),nested_eventual (ht.eventually he)] with x ha he
  have hu : AnalyticAt ℂ (fun v : Point n Y => (x.1,x.2,v)) 0 :=
    analyticAt_const.prod (analyticAt_const.prod analyticAt_id)
  have hh : AnalyticAt ℂ (fun v => F (x+v)) 0 := (ha.self_of_nhds.comp_of_eq hu rfl).congr he
  have hv : AnalyticAt ℂ (fun w : Point n Y => w-x) x := analyticAt_id.sub analyticAt_const
  exact (hh.comp_of_eq hv (sub_self x)).congr (Eventually.of_forall fun z => congrArg F ((add_comm x (z-x)).trans (sub_add_cancel z x)))

omit [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] in
lemma JetDisplaced.displaced (h : L.JetDisplaced bg y F g) : L.Displaced bg y F g :=
  JetTrace.trace h

end Hilbert16.Flags.Layout
