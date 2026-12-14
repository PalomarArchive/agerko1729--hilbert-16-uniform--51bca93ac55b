module

public import Hilbert16.Flags.AxisSample
public import Hilbert16.Flags.Intrinsic.SolveBlur
public import Hilbert16.Flags.Intrinsic.RecoveredShift

@[expose] public section

/-! The restored graph gives an analytic real representative.
It also supplies the exact moving sample for the next state. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α ι : Type} [Fintype ι] {D : System α} {B : Box} {T : Parameter}
  {G : StateGraph D B} {H : StateGraph D (T.box B)} {f : (T.box B).Scalar} {u : B.Scalar}
  {bg : Fin (D.n+1) → (ι→ℂ) → ℂ} {P : Profile D.n ι} {C : P.Columns (B.Y × ℝ)} {y : ι→ℝ}
  {g : α → ℂ × (ι→ℂ) → ι→ℂ} {view : B.X × (B.Y × ℝ) → Point D.n (ι→ℂ)}
  {A : Tree D.n (ι→ℂ) (D.n+1)} {c : ℝ} {M : ℝ}
local notation "L" => D.wide
local notation "σ" => RealProfile.axisFilter L bg g y
local notation "F" => RealProfile.field L bg g A
local notation "v" => C.vertical
local notation "Q" => P.step (Complexify.lift v) A
local notation "g'" => RealProfile.inheritState v F g
local notation "σ'" => RealProfile.axisFilter L bg g' y
local notation "V" => B.X × B.Y

variable (h : H.AxisGeometry D.wide bg y P g C view (RealProfile.axisFilter D.wide bg g y))
    (Z : RootOnBlur T f u)
local notation "s" => T.sectionAt Z.root
local notation "w" => view ∘ s
include Z

lemma RootOnBlur.section_agrees : s =ᶠ[B.nearby] T.sectionAt u :=
  Z.agrees.mono fun _ hx => Prod.ext rfl (Prod.ext rfl hx)

include h

lemma AxisGeometry.zero_restored (ha : ∀ᶠ z in σ,AnalyticAt ℂ A.root z)
    (he : A.root ∘ view =ᶠ[(T.box B).nearby] Complex.ofReal ∘ f) :
    ∀ᶠ x in B.blurred,A.root (w x)=0 := by
  have ht : ∀ᶠ x in (T.box B).blurred,AnalyticAt ℝ (A.root ∘ view) x := by
    filter_upwards [h.analytic,h.reaches.eventually ha] with x hx hg
    exact (hg.restrictScalars (𝕜:=ℝ)).comp hx
  have hu : ∀ᶠ x in (T.box B).blurred,AnalyticAt ℝ (Complex.ofReal ∘ Z.field) x :=
    Z.analytic.mono fun _ hx => (Complex.ofRealCLM.analyticAt _).comp hx
  have hz := Box.unique_blur ht hu (he.trans (Z.reads.symm.fun_comp Complex.ofReal))
  filter_upwards [Z.section_blur.eventually hz,Z.solves] with x hx hs
  exact hx.trans (congrArg Complex.ofReal hs)

theorem AxisGeometry.step (hp : G.RealPivot T H f u)
    (hv : RealProfile.Pivot (RealProfile.moving D.swell 0) y v F c)
    (hz : ∀ᶠ x in B.blurred,A.root (w x)=0) :
    G.AxisGeometry L bg y Q g' (C.step A) w σ' := by
  obtain ⟨a,ha,hs⟩ := h.samples
  have he := C.step_center A h.center
  refine of_samples (C.step A) he (ha.comp Z.section_blur) ?_ ?_ ?_ ?_
  · let U (x : V) := (C.step A).window y (incline B.Y x.2)
    let W (x : V) := retract (U x)
    have hw (x) : Complexify.lift (W x) = U x := (C.step A).window_real _ _
    have hh := ((C.step A).window_analytic y (incline B.Y B.b)).continuousAt.tendsto
    rw [show (C.step A).window y (incline B.Y B.b) = Complexify.lift y by rw [←he,Profile.Columns.window_center]] at hh
    have hr : Continuous (retract (ι:=ι)) := by unfold retract;fun_prop
    have hW : Tendsto W B.blurred (𝓝 y) :=
      hr.continuousAt.tendsto.comp (hh.comp (((incline B.Y).continuous.tendsto _).comp tendsto_snd))
    have hT : Tendsto (fun x => Z.root x-T.c) B.blurred (𝓝 0) := by simpa using Z.limit.sub_const T.c
    have hU (x : V) : C.window y (incline (B.Y × ℝ) (s x).2) =
        Complexify.lift (W x) + ((Z.root x-T.c:ℝ):ℂ) • Complexify.lift v := by
      rw [hw]
      exact C.window_split A h.center _ _
    have hi : ∀ᶠ x in B.blurred,F (a (s x)) (0,Complexify.lift (W x)+((Z.root x-T.c:ℝ):ℂ) • Complexify.lift v)=0 := by
      filter_upwards [Z.section_blur.eventually hs,hz] with x hx hz
      rw [←hU]
      exact (congrArg A.root hx).trans hz
    filter_upwards [hv.inherits (g:=g) (ha.comp Z.section_blur) hW hT hi,Z.section_blur.eventually hs] with x hx hu
    rw [←hU x,hw x] at hx
    change (L).jointPoint bg (a (s x)) (0,g' (a (s x)) (0,U x))=_
    exact (congrArg (fun z => (L).jointPoint bg (a (s x)) (0,z)) hx).trans hu
  · filter_upwards [Z.section_blur.eventually h.analytic,Z.section_analytic] with x hx hu
    exact hx.comp hu
  · filter_upwards [Z.section_blur.eventually h.first] with x hx
    refine hx.trans ?_
    rw [H.terminal_value,G.terminal_value,hp.free]
    rfl
  filter_upwards [Z.section_agrees,hp.section_near.eventually h.scales,hp.state] with x hx hu hs i
  rw [comp_apply,hx,hu]
  exact congrArg (fun e => (D.W.Z i.rev e:ℂ)) (Prod.ext (DFunLike.congr_fun hp.free _).symm hs.symm)

end Hilbert16.Insertion.StateGraph
