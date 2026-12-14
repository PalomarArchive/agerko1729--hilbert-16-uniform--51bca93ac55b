module

public import Hilbert16.Flags.Segment.Differentiate

@[expose] public section

/-! Local differentiability of the individual pieces along
the free ordinary directions, including the two terminal germs. -/

noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Response TrialSegment Implicit Gaussian Complexify Transfer
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n r : ℕ} {L : Layout f l n}
  {y : ι → ℝ} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {i : Fin (n+1)} {side : Bool}
  {S : Support} {F : Point n (ι→ℂ) → ℂ} {G : ℝ → Point n (ι→ℂ) → ℂ}
  {D : Tree n (ι→ℂ) (r+1)} {J : Set (ι→ℂ)}
local notation "ℬ" => L.sampleBorder y bg i side

theorem sample_balanced : ∀ᶠ w in ℬ,L.Balanced bg w := by
  intro β m _ d B C p P Q h ht hp
  filter_upwards [h.reach.filter_mono (P.border_le ..)] with x hx
  rw [hx.point];exact L.joint_balanced _ _ _

attribute [local irreducible] sampleBorder

theorem sample_analytic (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y)) :
    ∀ᶠ w in ℬ,∀ j,L.dep j → AnalyticAt ℂ (bg j) w.2 := by
  rw [eventually_all]
  refine fun j => ?_
  by_cases hj : L.dep j
  · exact (sample_center.eventually (hg j hj).eventually_analyticAt).mono fun _ hw _ => hw
  exact .of_forall fun _ h => (hj h).elim

variable (v : ι → ℂ)
local notation "𝓛" => line L bg (0,v)
lemma trial_real (w : Point n (ι→ℂ)) : L.trialPoint bg v w ∘ Complex.ofReal = 𝓛 w := by
  funext t
  simp only [comp_apply,trialPoint,Response.line]
  rw [show (t:ℂ) = t • (1:ℂ) by simp [Complex.real_smul],smul_assoc,one_smul]

variable [l.NeBot]
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
include hg hs

theorem sample_regular (hi : i.val = r) (hJ : J ∈ 𝓝 (lift y)) (hD : D.Legal J)
    (hf : ∃ S,∀ᶠ A in atTop,L.RowFreezes bg y A i D.root S)
    (hk : ∀ t ∈ D.support.set,i ≠ 0 → ∃ S,∀ᶠ A in atTop,L.RowFreezes bg y A (prev i) (D.next t).root S)
    {t : ℝ} (ht : t ∈ D.support.set) :
    ∀ᶠ w in ℬ,DifferentiableAt ℝ (D.root ∘ 𝓛 w) 0 ∧ DifferentiableAt ℝ ((D.next t).root ∘ 𝓛 w) 0 := by
  have h₁ : ∀ᶠ w in ℬ,DifferentiableAt ℝ (D.root ∘ 𝓛 w) 0 ∧ DifferentiableAt ℝ (sidePiece i D t ∘ 𝓛 w) 0 := by
    unfold sampleBorder
    intro β m _ d B C p P Q h hu hp
    have he : P.point =ᶠ[P.border p i side] fun x => L.trialPoint bg v (P.point x) 0 := by
      filter_upwards [(h.arrives_border hu hp i side).eventually sample_balanced] with x hx
      simp [trialPoint,hx.fixed]
    obtain ⟨⟨_,hb⟩,hh⟩ := h.along_rows hu hg hs hp he hi hJ hD hf hk 1
    filter_upwards [hb.smooth,(hh t ht).smooth] with x hx hy
    have ht {F : Point n (ι→ℂ) → ℂ} (hf : ContDiffAt ℝ 1 (F ∘ L.trialPoint bg v (P.point x)) 0) :
        DifferentiableAt ℝ (F ∘ 𝓛 (P.point x)) 0 := by
      rw [← trial_real,← Function.comp_assoc]
      exact (hf.differentiableAt one_ne_zero).comp (f:=Complex.ofReal) (0:ℝ) Complex.ofRealCLM.differentiableAt
    exact ⟨ht hx,ht hy⟩
  refine (h₁.and ((sample_balanced (side:=side) (L:=L) (bg:=bg) (y:=y) (i:=i)).and (sample_analytic hg))).mono ?_
  rintro w ⟨hw,hb,ha⟩
  have hp := (line_derivative L bg (0,v) w hb ha).differentiableAt
  have hc : DifferentiableAt ℝ (fun s => (𝓛 w s).1 i) 0 :=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (n+1) => ℂ) i).differentiableAt.comp _ hp.fst
  have hW : DifferentiableAt ℝ (Expansion.weight (coord i) t ∘ 𝓛 w) 0 :=
    (hc.const_mul (t:ℂ)).cexp
  refine ⟨hw.1,(hW.mul hw.2).congr_of_eventuallyEq (.of_forall fun s => ?_)⟩
  simp only [sidePiece,Pi.mul_apply,comp_apply,Expansion.weight,← mul_assoc,← Complex.exp_add,
    Complex.ofReal_neg,neg_mul,add_neg_cancel,Complex.exp_zero,one_mul]

end Hilbert16.Flags.Layout
