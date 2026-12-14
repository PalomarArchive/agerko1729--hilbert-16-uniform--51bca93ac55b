module

public import Hilbert16.Flags.DeltaRing

@[expose] public section

/-! An ordinary state whose coordinate germs belong to the
intrinsic differential ring gives membership of every scale
monomial, including when the backgrounds have moved. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Elimination Box.GermRing
variable {α : Type} {D : System α} {B : Box} (G : StateGraph D B)
  {f : B.Scalar} {h : D.box.Scalar}

def Recorded := ∀ p : D.box.Y →L[ℝ] ℝ, p ∘ G.state ∈ G.chart.universal.full

lemma regular_layer (hf : G.W.Regular f) : G.chart.universal.Layer 0 f := by
  refine ⟨?_,hf.analytic G.scales_analytic⟩
  intro γ E C H bg h g P
  exact h.probe.regular_signed (P.regular_pull.regular G.scales_analytic H.scales_analytic hf)

theorem ordinary_full {s : B.Y → ℝ} (hs : AnalyticAt ℝ s B.b) : s ∘ Prod.snd ∈ G.chart.universal.full := by
  refine Operates.apply (R := G.chart.universal.complete) (Operates.complete G.chart.universal_operations) ?_ (Box.tendsto_nearby tendsto_snd (.of_forall fun _ => continuousAt_snd)) hs
  intro p k
  induction k with
  | zero => exact G.regular_layer (G.W.regular_ordinary (p.analyticAt _))
  | succ k ih =>
    have hu := Delta.affine G.chart.universal k (p.comp (ContinuousLinearMap.snd ℝ _ _)) 0
    exact ⟨ih,(hu.congr (.of_forall fun _ => add_zero _)).regular⟩

structure Recording (R : B.GermRing) : Prop where
  coordinate : ∀ p : D.box.Y →L[ℝ] ℝ, p ∘ G.state ∈ R.full
  operates : R.Operates
  power : ∀ e, G.W.monomial e ∈ R.ring

variable {G} {R : B.GermRing} (hr : G.Recording R)
include hr

theorem Recording.state {s : D.box.Y → ℝ} (hs : AnalyticAt ℝ s G.c) : s ∘ G.state ∈ R.full :=
  Operates.apply (R := R.complete) (Operates.complete hr.operates) hr.coordinate
    (Box.tendsto_nearby G.target (G.analytic.mono fun _ h => h.continuousAt)) hs

lemma Recording.exp_layer {k : ℕ} (hp : ∀ e, R.Layer k (G.W.monomial e))
    (hh : h ∈ D.W.forms) : R.Layer k ((Real.exp ∘ h) ∘ G.push) := by
  obtain ⟨a,p,c,he⟩ := hh
  have hu := hr.state (s := fun y => Real.exp (p y + c)) (((p.analyticAt _).add analyticAt_const).rexp)
  refine ((hp a).mul (hu k)).congr (.of_forall fun z => ?_)
  rw [G.mono]
  simp only [Pi.mul_apply,comp_apply,he,Scales.monomial,Real.exp_add,push]

lemma Recording.node_delta {k : ℕ} (hp : ∀ e, R.Layer k (G.W.monomial e))
    (i : Fin (D.n+1)) : R.Delta k (D.node i ∘ G.push) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases hi : D.M.dep i
    · have hh (j) : R.Delta k (D.M.coeff i j • (D.node j ∘ G.push)) := by
        by_cases hc : D.M.coeff i j = 0
        · rw [hc,zero_smul]
          simpa only [zero_apply,add_zero,Pi.zero_def] using Delta.affine R k 0 0
        exact (ih j ((D.M.coeff_le_child hc).trans_lt (D.M.child_lt hi))).smul _
      have hb : D.bg i ∘ G.state ∈ R.full :=
        hr.state (((D.affine_bg i).choose.analyticAt _).add analyticAt_const)
      have ha : R.Delta k (D.logForm i ∘ G.push) := by
        refine ((Delta.sum Finset.univ fun j _ => hh j).add (delta hb k)).congr (.of_forall fun z => ?_)
        simp only [System.logForm,Pi.add_apply,Pi.smul_apply,Finset.sum_apply,comp_apply,push]
      rw [D.exp_form hi]
      exact ha.exp (hr.exp_layer hp (D.log_form_mem i))
    rw [D.free_node hi]
    let L := ((ContinuousLinearMap.proj (D.index hi)).comp G.free.toContinuousLinearMap).comp
      (ContinuousLinearMap.fst ℝ B.X B.Y)
    exact (Delta.affine R k L 0).congr (.of_forall fun _ => add_zero _)

theorem Recording.monomial (a : Exponent (D.n+1)) : G.W.monomial a ∈ R.full := by
  intro k
  induction k generalizing a with
  | zero => exact ⟨hr.power a,(G.W.regular_monomial a).analytic G.scales_analytic⟩
  | succ k ih =>
    have hu : R.Delta k (G.W.charge a) :=
      Delta.sum _ fun i _ => (hr.node_delta ih i.rev).smul _
    have hv : R.Delta k (-G.W.charge a) := by simpa using hu.smul (-1)
    exact ⟨ih a,(hv.exp (ih a)).regular⟩

theorem Recording.exponential (hh : h ∈ D.W.forms) : (Real.exp ∘ h) ∘ G.push ∈ R.full :=
  fun k => hr.exp_layer (fun e => hr.monomial e k) hh

lemma Recording.derivative (i : Fin (D.n+1)) (v) : Scales.diff (G.W.Z i) v ∈ R.full :=
  fun k => (hr.node_delta (fun e => hr.monomial e k) i.rev).regular v

theorem Recording.normalize (hf : f ∈ R.full) (e : Exponent (D.n+1)) : G.W.normalize e f ∈ R.full := by
  refine Box.GermRing.congr (R.full.mul_mem hf (hr.monomial (-e))) (.of_forall fun w => ?_)
  change f w * G.W.monomial (-e) w = f w / G.W.monomial e w
  rw [eq_div_iff (G.W.pos _ _).ne',mul_assoc,← Pi.mul_apply,← Scales.add,neg_add_cancel,Scales.one,Pi.one_apply,mul_one]

omit hr
lemma Recorded.recording (h : G.Recorded) : G.Recording G.chart.universal :=
  ⟨h,G.chart.universal_operations,fun a => (G.regular_layer (G.W.regular_monomial a)).1⟩

theorem Recorded.monomial (hr : G.Recorded) (a : Exponent (D.n+1)) : G.W.monomial a ∈ G.chart.universal.full :=
  hr.recording.monomial a

theorem Recorded.exponential (hr : G.Recorded) (hh : h ∈ D.W.forms) :
    (Real.exp ∘ h) ∘ G.push ∈ G.chart.universal.full :=
  hr.recording.exponential hh

end Hilbert16.Insertion.StateGraph

