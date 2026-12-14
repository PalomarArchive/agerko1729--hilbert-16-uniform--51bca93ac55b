module

public import Hilbert16.Flags.DisplacedAssign
public import Hilbert16.Flags.Freezing.Solve

@[expose] public section

/-! The operations of `DisplacedAssign` preserve frozen jets. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {Y : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → Y → ℂ} {y : Y} {e : Exponent (n+1)}

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y]
lemma JetDisplaced.power [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] (he : 0 < e) :
    L.JetDisplaced bg y (powerFn e) 0 := by
  let a : Y × Point n Y → ℂ := powerFn e ∘ Prod.snd
  let D : Tree n (Y × Point n Y) (n+1) := Tree.atom le_rfl e a
  have hd : L.JetResolved (liftBG bg (Point n Y)) univ D :=
    JetResolved.atom he.le (fun _ _ => (analytic_powerFn _ _).comp analyticAt_snd)
  refine ⟨D,⟨univ,univ_mem,hd⟩,Eventually.of_forall ?_,?_⟩
  · intro x
    rw [show D = _ from rfl,Tree.atom_root,Tree.atomFn,comp_apply,shift_powerFn]
    rfl
  simp [D,Tree.center_atom,he.ne]

end Hilbert16.Flags.Layout

namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {X Y E : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  [IsScalarTower ℝ ℂ Y] [CompleteSpace Y]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X]
  {bg : Fin (n+1) → Y → ℂ} {x : X} {y : Y}
  {v : X → Fin (n+1) → ℂ} {k r : X → Y}


theorem JetDisplaced.place {F : Point n Y → ℂ} {g : Y → ℂ} (hf : L.JetDisplaced bg y F g)
    (hk : AnalyticAt ℂ k x) (hr : AnalyticAt ℂ r x) (hv : AnalyticAt ℂ v x)
    (h₁ : k x = y) (h₂ : r x = y) (h₃ : v x = 0) :
    L.JetDisplaced (fun i => bg i ∘ k) x (F ∘ place v r) (g ∘ r) := by
  let u := fun t : X × Point n X => (k t.1,t.2.1 + v (shiftOrd t),r (shiftOrd t)-k t.1)
  have he : u (x,0) = (y,0) := by simp [u,shiftOrd,h₁,h₂,h₃]
  have ha : AnalyticAt ℂ u (x,0) := by
    have hs := analytic_shiftOrd (x,(0 : Point n X))
    have hb : AnalyticAt ℂ (fun t : X × Point n X => k t.1) (x,0) := hk.comp_of_eq analyticAt_fst rfl
    exact hb.prod (((analyticAt_fst.comp analyticAt_snd).add (hv.comp_of_eq hs (add_zero _))).prod
      ((hr.comp_of_eq hs (add_zero _)).sub hb))
  unfold JetDisplaced at hf
  rw [← he] at hf
  refine (hf.pull ha).congr (Eventually.of_forall ?_) (Eventually.of_forall ?_)
  · intro w
    change F (w.1 + (w.2.2.1 + v (shiftOrd w.2)), k w.2.1 + (r (shiftOrd w.2)-k w.2.1)) =
      F ((w.1+w.2.2.1) + v (shiftOrd w.2),r (shiftOrd w.2))
    rw [add_assoc,add_sub_cancel]
  intro t
  change g (k t.1 + (r (shiftOrd t)-k t.1)) = g (r (shiftOrd t))
  rw [add_sub_cancel]

theorem JetDisplaced.rebase {F : Point n Y → ℂ} {g : Y → ℂ} (hf : L.JetDisplaced bg y F g)
    (hk : AnalyticAt ℂ k x) (hr : AnalyticAt ℂ r x) (h₁ : k x = y) (h₂ : r x = y) :
    L.JetDisplaced (fun i => bg i ∘ k) x (F ∘ Prod.map id r) (g ∘ r) := by
  have hu := hf.place (v := fun _ => 0) hk hr analyticAt_const h₁ h₂ rfl
  have he : Layout.place (n := n) (fun _ => 0) r = Prod.map id r := by funext w; simp [Layout.place,Prod.map]
  rwa [he] at hu

theorem JetDisplacedMap.rebase [NormedAddCommGroup E] [NormedSpace ℂ E] {F : Point n Y → E} {g : Y → E}
    (hf : L.JetDisplacedMap bg y F g)
    (hk : AnalyticAt ℂ k x) (hr : AnalyticAt ℂ r x) (h₁ : k x = y) (h₂ : r x = y) :
    L.JetDisplacedMap (fun i => bg i ∘ k) x (F ∘ Prod.map id r) (g ∘ r) :=
  fun p => JetDisplaced.rebase (F := p ∘ F) (g := p ∘ g) (hf p) hk hr h₁ h₂

end Hilbert16.Flags.Layout



namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {Y E : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [LocallyCompactSpace Y]
  {bg : Fin (n+1) → Y → ℂ} {y : Y}

lemma JetDisplaced.sub {F G : Point n Y → ℂ} {g u : Y → ℂ}
    (hf : L.JetDisplaced bg y F g) (hg : L.JetDisplaced bg y G u) :
    L.JetDisplaced bg y (F-G) (g-u) := by
  let T := fun x (i : Bool) => if i then G x else F x
  let t := fun x (i : Bool) => if i then u x else g x
  have ht : ∀ i, L.JetDisplaced bg y (fun w => T w i) (fun w => t w i) := by
    rintro (_|_)
    · exact hf
    exact hg
  let P := (ContinuousLinearMap.proj false : (Bool → ℂ) →L[ℂ] ℂ) - ContinuousLinearMap.proj true
  exact JetDisplaced.operation ht (P.analyticAt _)

variable [NormedAddCommGroup E] [NormedSpace ℂ E]
  {U V : Point n Y → E} {u v : Y → E}

lemma JetDisplacedMap.sub (hf : L.JetDisplacedMap bg y U u) (hg : L.JetDisplacedMap bg y V v) :
    L.JetDisplacedMap bg y (U-V) (u-v) := by
  intro p
  have h := JetDisplaced.sub (F := p ∘ U) (g := p ∘ u) (G := p ∘ V) (u := p ∘ v) (hf p) (hg p)
  exact JetTrace.congr h (Eventually.of_forall fun _ => (map_sub p _ _).symm)
    (Eventually.of_forall fun _ => (map_sub p _ _).symm)

lemma JetDisplaced.add {F G : Point n Y → ℂ} {g u : Y → ℂ}
    (hf : L.JetDisplaced bg y F g) (hg : L.JetDisplaced bg y G u) :
    L.JetDisplaced bg y (F+G) (g+u) := by
  let T := fun x (i : Bool) => if i then G x else F x
  let t := fun x (i : Bool) => if i then u x else g x
  have ht : ∀ i, L.JetDisplaced bg y (fun w => T w i) (fun w => t w i) := by
    rintro (_|_)
    · exact hf
    exact hg
  let P := (ContinuousLinearMap.proj false : (Bool → ℂ) →L[ℂ] ℂ) + ContinuousLinearMap.proj true
  exact JetDisplaced.operation ht (P.analyticAt _)


lemma JetDisplacedMap.add (hf : L.JetDisplacedMap bg y U u) (hg : L.JetDisplacedMap bg y V v) :
    L.JetDisplacedMap bg y (U+V) (u+v) := by
  intro p
  have h := JetDisplaced.add (F := p ∘ U) (g := p ∘ u) (G := p ∘ V) (u := p ∘ v) (hf p) (hg p)
  exact JetTrace.congr h (Eventually.of_forall fun _ => (map_add p _ _).symm)
    (Eventually.of_forall fun _ => (map_add p _ _).symm)

variable [IsScalarTower ℝ ℂ Y] [CompleteSpace Y]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
  {b : E}

theorem JetDisplacedMap.assign (hf : L.JetDisplacedMap bg y U u) (hb : u y = b)
    {F : Point n (Y × E) → ℂ} {g : Y × E → ℂ} (hg : L.JetDisplaced (liftBG bg E) (y,b) F g) :
    L.JetDisplaced bg y (F ∘ insertArg U) (g ∘ graphArg u) := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  let H := fun x : Point n (Y × E) => x.2.2 - U (below x)
  let h := fun x : Y × E => x.2 - u x.1
  have ha : L.JetDisplacedMap (liftBG bg E) (y,b) (fun x => x.2.2) Prod.snd :=
    fun p => JetDisplaced.ordinary ((p.analyticAt _).comp analyticAt_snd)
  have hh : L.JetDisplacedMap (liftBG bg E) (y,b) H h :=
    ha.sub (hf.rebase (x := (y,b)) analyticAt_fst analyticAt_fst rfl rfl)
  have hd : (fderiv ℂ (fun t => h (y,t)) b).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.refl ℂ E,?_⟩
    exact ((hasFDerivAt_id (𝕜 := ℂ) b).sub_const (u y)).fderiv.symm
  obtain ⟨s,hs,he⟩ := hh.solve_shifted (by simp [h,hb]) hd
  have hc := (analytic_shiftOrd (y,(0 : Point n Y))).continuousAt.tendsto
  simp only [shiftOrd,Prod.snd_zero,add_zero] at hc
  refine JetTrace.congr (hs hg) ?_ ?_
  · filter_upwards [he] with x hx
    exact congrArg (fun z => F (append (shiftPoint x,z))) (sub_eq_zero.mp hx)
  filter_upwards [hc.eventually s.solves_center] with x hx
  exact congrArg (fun z => g (shiftOrd x,z)) (sub_eq_zero.mp hx)

end Hilbert16.Flags.Layout
