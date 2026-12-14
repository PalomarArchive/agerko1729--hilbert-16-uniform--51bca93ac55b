module

public import Hilbert16.Flags.TestSigned
public import Hilbert16.Flags.DependentTangent

@[expose] public section

/-! Complex transfer expressions closed under every partial
derivative before the dependent coordinates are regenerated. -/

noncomputable section
open Set Function Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α Y : Type} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  (bg : Fin (n+1) → Y → ℂ) (y : Y)

inductive TestTerm : (Point n Y → ℂ) → Prop
  | input {F g} (h : L.Displaced bg y F g) : TestTerm F
  | ordinary {g} (h : AnalyticAt ℂ g y) : TestTerm (g ∘ Prod.snd)
  | power (e : Exponent (n+1)) : TestTerm (powerFn e)
  | scale {i : Fin (n+1)} (h : L.dep i) (hb : AnalyticAt ℂ (bg i) y) : TestTerm (fun w => w.1 i)
  | add {F G} (h : TestTerm F) (k : TestTerm G) : TestTerm (F+G)
  | mul {F G} (h : TestTerm F) (k : TestTerm G) : TestTerm (F*G)
  | congr {F G} (h : TestTerm F) (he : ∀ᶠ w in L.interiorFilter bg y,F =ᶠ[𝓝 w] G) : TestTerm G

namespace TestTerm
variable {L bg y} {F : Point n Y → ℂ}

lemma const (a : ℂ) : L.TestTerm bg y (fun _ => a) := ordinary (g := fun _ => a) analyticAt_const

lemma sum {ι : Type*} {F : ι → Point n Y → ℂ} (s : Finset ι) (h : ∀ i ∈ s,L.TestTerm bg y (F i)) :
    L.TestTerm bg y (∑ i ∈ s,F i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty];exact const 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun _ hx => h _ (Finset.mem_insert_of_mem hx))

variable [IsScalarTower ℝ ℂ Y] [ProperSpace Y]

theorem signed (h : L.TestTerm bg y F) : L.TestSigned bg y F := by
  induction h with
  | input h => exact h.signed_core
  | ordinary h => exact TestSigned.ordinary h
  | power e =>
    have hh := TestSigned.atom (L := L) (bg := bg) (y := y) (g := fun _ => 1) e analyticAt_const
    change L.TestSigned bg y (powerFn e * 1) at hh
    rwa [mul_one] at hh
  | scale h hb => exact TestSigned.scale h hb
  | add _ _ ih ik => exact ih.add ik
  | mul _ _ ih ik => exact ih.mul ik
  | congr _ he ih =>
    exact ih.transfer ((ih.analytic.and he).mono fun _ hx => hx.1.congr hx.2)
      (he.mono fun _ h => h.self_of_nhds)

theorem gradient (h : L.TestTerm bg y F) (v : Point n Y) : L.TestTerm bg y (fun w => fderiv ℂ F w v) := by
  induction h with
  | input h =>
    refine (input (h.line v)).congr ?_
    filter_upwards [h.signed_core.analytic] with x hx
    exact hx.eventually_analyticAt.mono fun _ hw => hw.differentiableAt.lineDeriv_eq_fderiv
  | @ordinary g h =>
    let e := ContinuousLinearMap.apply ℂ ℂ v.2
    refine (ordinary ((e.analyticAt _).comp h.fderiv)).congr ?_
    filter_upwards [(L.interiorFilter_snd bg y).eventually h.eventually_analyticAt] with x hx
    filter_upwards [(continuous_snd.tendsto x).eventually hx.eventually_analyticAt] with w hw
    exact (DFunLike.congr_fun (hw.differentiableAt.hasFDerivAt.comp w hasFDerivAt_snd).fderiv v).symm
  | power e =>
    let p := -(∑ i, (ofLex e i : ℂ) • ((ContinuousLinearMap.proj (down le_rfl i)).comp
      (ContinuousLinearMap.fst ℂ (Fin (n+1) → ℂ) Y)))
    have he : powerFn e = fun w => Complex.exp (p w) := by
      funext w
      change Complex.exp (-∑ i, (ofLex e i:ℂ) * w.1 (down le_rfl i)) = _
      simp [p]
    refine ((power e).mul (const (p v))).congr (.of_forall fun _ => .of_forall fun w => ?_)
    rw [he]
    exact (DFunLike.congr_fun (p.hasFDerivAt.cexp).fderiv v).symm
  | @scale i _ _ =>
    let p := (ContinuousLinearMap.proj i : (Fin (n+1) → ℂ) →L[ℂ] ℂ).comp (ContinuousLinearMap.fst ℂ _ Y)
    exact (const (p v)).congr (.of_forall fun _ => .of_forall fun w => (DFunLike.congr_fun (p.fderiv (x := w)) v).symm)
  | add hf hg ih ik =>
    refine (ih.add ik).congr ?_
    filter_upwards [hf.signed.analytic,hg.signed.analytic] with w hw hx
    filter_upwards [hw.eventually_analyticAt,hx.eventually_analyticAt] with u hw hx
    simp only [Pi.add_apply,fderiv_add hw.differentiableAt hx.differentiableAt,add_apply]
  | mul hf hg ih ik =>
    refine ((hf.mul ik).add (hg.mul ih)).congr ?_
    filter_upwards [hf.signed.analytic,hg.signed.analytic] with w hw hx
    filter_upwards [hw.eventually_analyticAt,hx.eventually_analyticAt] with u hw hx
    simp only [Pi.add_apply,Pi.mul_apply,fderiv_mul hw.differentiableAt hx.differentiableAt,add_apply,smul_apply,smul_eq_mul]
  | congr h he ih =>
    exact ih.congr (he.mono fun _ h => (h.fderiv (𝕜 := ℂ)).mono fun _ hx => DFunLike.congr_fun hx v)

end TestTerm
end Hilbert16.Flags.Layout

