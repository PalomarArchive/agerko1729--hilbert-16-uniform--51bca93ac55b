module

public import Hilbert16.Flags.PresentedRing
public import Hilbert16.Flags.RegularGraphPull
public import Hilbert16.Insertion.Channels

@[expose] public section

/-! The signed algebra contains all convergent expressions on the
initial flags and on charts with independent analytic backgrounds. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Elimination.Box.GermRing
variable {B : Box} {R : B.GermRing}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : B.X × B.Y → E} {b : E}

lemma Operates.apply (h : R.Operates) (hf : ∀ p : E →L[ℝ] ℝ, p ∘ F ∈ R.ring)
    (ht : Tendsto F B.nearby (𝓝 b)) {s : E → ℝ} (hs : AnalyticAt ℝ s b) : s ∘ F ∈ R.ring := by
  let P : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := (LinearEquiv.ofFinrankEq E _ (by simp)).toContinuousLinearEquiv
  have hu := h (F := P ∘ F) (b := P b)
    (fun i => hf ((ContinuousLinearMap.proj i).comp P.toContinuousLinearMap))
    (P.continuous.continuousAt.tendsto.comp ht)
    (hs.comp_of_eq (P.symm.analyticAt _) (P.symm_apply_apply _))
  simpa only [comp_def,ContinuousLinearEquiv.symm_apply_apply] using hu

end Hilbert16.Elimination.Box.GermRing

namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer Box.GermRing
variable {α I : Type} {B : Box} {D : System α} {G : StateGraph D B}
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ}
  (h : G.Probe (incline B.Y) bg Prod.snd) {f : B.Scalar}
include h

theorem Probe.presented_composition [Fintype I] {s : I → Exponent (D.n+1)} (hs : ∀ i, 0 < s i)
    {g : B.Y × (I → ℝ) → ℝ} (hg : AnalyticAt ℝ g (B.b,0)) :
    g ∘ G.W.args s ∈ (G.presented bg).ring := by
  have ht := G.W.args_limit G.scales_analytic hs
  refine Operates.apply h.operates (fun p => ?_) ht hg
  let p₁ := p.comp (ContinuousLinearMap.inl ℝ B.Y (I → ℝ))
  let p₂ := p.comp (ContinuousLinearMap.inr ℝ B.Y (I → ℝ))
  have h₁ := mem (h.presented_ordinary (p₁.analyticAt _))
  have h₂ : p₂ ∘ (Prod.snd ∘ G.W.args s) ∈ (G.presented bg).ring :=
    h.operates (fun i => G.presented_monomial _ _ _ (s i)) (continuous_snd.continuousAt.tendsto.comp ht) (p₂.analyticAt _)
  refine (G.presented bg).germ ((G.presented bg).ring.add_mem h₁ h₂) (.of_forall fun w => ?_)
  change p ((G.W.args s w).1,0) + p (0,(G.W.args s w).2) = p (G.W.args s w)
  rw [← map_add]
  simp

theorem Probe.regular_signed (hf : G.W.Regular f) : f ∈ (G.presented bg).ring := by
  obtain ⟨P,I,hP,hI,A,t,ht,he⟩ := hf
  refine (G.presented bg).germ ?_ he
  rw [Scales.generated_eq_sum]
  exact (G.presented bg).ring.sum_mem (fun i _ => (G.presented bg).ring.mul_mem
    (G.presented_monomial _ _ _ _) (h.presented_composition A.pos (ht i)))

theorem Probe.regular_full (hd : G.W.Differential) (hf : G.W.Regular f) : f ∈ (G.presented bg).full :=
  closed (P := G.W.Regular) (fun _ h' => h.regular_signed h')
    (fun _ h' => (h'.derivatives hd).analytic) (fun _ h' => (h'.derivatives hd).regular) hf

theorem Probe.presented_normalize (hd : G.W.Differential) (hf : f ∈ (G.presented bg).full) (e : Exponent (D.n+1)) :
    G.W.normalize e f ∈ (G.presented bg).full := by
  have hh := h.regular_full hd (G.W.regular_monomial (-e))
  refine Box.GermRing.congr ((G.presented bg).full.mul_mem hf hh) (.of_forall fun w => ?_)
  change f w * G.W.monomial (-e) w = f w / G.W.monomial e w
  rw [eq_div_iff (G.W.pos _ _).ne',mul_assoc,← Pi.mul_apply,← Scales.add,neg_add_cancel,Scales.one,Pi.one_apply,mul_one]

end Hilbert16.Insertion.StateGraph

namespace Hilbert16.Interior.Bridge
open Elimination Insertion Flags
variable {n : ℕ} {z : ℕ → Fin n → ℝ} (C : Flagged z)

abbrev signedRing := ((baseGraph C).presented (System.start C).complexBG).full

theorem regular_signedRing {f : C.box.Scalar} (h : C.weights.Regular f) : f ∈ signedRing C := by
  have hc := (System.start C).physical_initial (System.total_start C)
  rw [← base_weight] at h
  exact hc.probe.regular_full (System.start C).differential h

def signedRings : Rings := ⟨@signedRing,@regular_signedRing⟩

end Hilbert16.Interior.Bridge

