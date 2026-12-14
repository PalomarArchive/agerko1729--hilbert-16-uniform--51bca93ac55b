module

public import Hilbert16.Flags.PivotCorrection

@[expose] public section

/-! The scalar Taylor predictor is added to the actual
ordinary target before correcting the root. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters.RootArc
open Complexify Transfer
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} {P : L.ArcCenters m B y}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {w : ι → ℂ} {F : Point n (ι → ℂ) → ℂ} {c : ℂ}
  (R : P.RootArc bg w F) (v : β → ℝ) (t : β → ι → ℂ)

def stream (d : ℕ) (x : β) : Gaussian.Request ι d :=
  { R.request v t d x with jets := fun j => R.ordinary (j.val+1) x }

def piece (j : ℕ) (x : β) : ℂ := TrialSegment.divided j (v x) • (Complex.I^j * R.solved j x)

def series (d : ℕ) (x : β) := ∑ j : Fin (d+2),R.piece v (j.val+1) x

def pose (d : ℕ) (x : β) := t x + R.series v d x • w

def predictor (d : ℕ) := R.target v (R.pose v t d) d

def fiber (_R : P.RootArc bg w F) (v : β → ℝ) (t : β → ι → ℂ) (x : β) (s : ℂ) := P.field bg F x (Flags.point (P.u x) (v x),t x + s • w)

def selection (d : ℕ) (x : β) := R.series v d x + nearestZero (fun s => R.fiber v t x (R.series v d x+s))

lemma taylor (d : ℕ) :
    ∀ᶠ x in m,(R.request v (R.pose v t d) d x).taylor = (R.stream v t d x).taylor + R.series v d x • w := by
  have hv : ∀ᶠ x in m,∀ j : Fin (d+2),lift (R.jets (j.val+1) x) = lift (R.ordinary (j.val+1) x)+R.solved (j.val+1) x • w :=
    eventually_all.mpr fun _ => R.split _ (by omega)
  filter_upwards [hv] with x hx
  funext i
  simp only [Gaussian.Request.taylor,request,stream,point_im,sample,Pi.add_apply,Pi.smul_apply,smul_eq_mul,series,Finset.sum_mul,
    add_assoc,← Finset.sum_add_distrib]
  apply congrArg (fun a => (P.val x i:ℂ)+a)
  refine Finset.sum_congr rfl fun j _ => ?_
  have hr : (R.jets (j.val+1) x i:ℂ) = R.ordinary (j.val+1) x i + R.solved (j.val+1) x * w i := congrFun (hx j) i
  rw [hr,piece]
  simp only [real_smul]
  ring

variable {v t}
theorem predicts {C : ℝ} (h : ∀ᶠ x in m,(R.stream v t d x).close C) :
    ∀ᶠ x in m,(R.request v (R.pose v t d) d x).close C := by
  filter_upwards [h,R.taylor v t d] with x hx he
  rw [Gaussian.Request.close,he]
  change ‖t x + R.series v d x • w - ((R.stream v t d x).taylor + R.series v d x • w)‖ ≤ _
  rw [add_sub_add_right_eq_sub]
  exact hx

variable [l.NeBot]
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  {W₀ : Filter (Point n (ι → ℂ))} (hp : L.PivotProfile y bg w F c W₀)
include hg hs hp

theorem reaches (hd : 0 < d) {C : ℝ} (hv : Tendsto v m (𝓝 0)) (ht : ∀ᶠ x in m,(R.stream v t d x).close C) :
    ∀ᶠ x in m,∀ s,L.trialPoint bg w ((R.predictor v t d).point x) s =
      L.jointPoint bg (P.a x) (Flags.point (P.u x) (v x),t x+(R.series v d x+s) • w) := by
  have hr := R.recedes hg hs hp hv (R.predicts ht)
  have hq : (R.predictor v t d).TargetJets bg _ := request_jets P.far _ hg hr hd
  filter_upwards [hq.reach] with x hx s
  rw [hx.point,L.joint_trial,add_smul,← add_assoc];rfl

end Hilbert16.Flags.Layout.ArcCenters.RootArc
