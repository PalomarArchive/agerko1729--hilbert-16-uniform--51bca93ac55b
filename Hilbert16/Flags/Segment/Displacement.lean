module

public import Hilbert16.Flags.Segment.Shift
public import Hilbert16.Flags.Segment.Rate

@[expose] public section

/-! A transverse displacement propagates through every earlier
dependent scale with arbitrarily little loss of exponential rate. -/

noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Response TrialSegment Implicit Gaussian Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {k : Filter γ}
  {f : Frame α} {n d : ℕ} {B A p C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β → Gaussian.Request ι d} {i j : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {P : L.TargetFamily m B (Y:=ι → ℂ)}
  {φ : γ → β} (hφ : Tendsto φ k m) (v : ι → ℂ) (s : γ → ℂ)

variable (h : P.TargetJets bg Q)
include h in
lemma TargetJets.log_dep (hj : L.dep j) : ∀ᶠ x in m,P.path j x = (∑ t,(L.coeff j t:ℂ)*(P.point x).1 t)+bg j (P.ord x) := by
  filter_upwards [h.reach] with x hx
  rw [TargetFamily.path,L.path_rule,rule,ite_eq_left hj,hx.target j hj];rfl

variable {V : γ → ℝ} {a : ℝ} {e : Filter γ}
local notation "W" => P.slide bg hφ v s
local notation "R" => requestSlide v s Q φ

include h in
theorem TargetJets.displaced (h' : (W).TargetJets bg R) (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
    (hy : Tendsto P.ord m (𝓝 (lift y))) (he : e ≤ k) (hu : Tendsto V e atTop)
    (ha : 0 < a) (hs : Rate e V a s)
    (hx : ∀ j ≤ i,Rate e V 0 (fun x => (P.point (φ x)).1 j)) :
    ∀ j ≤ i,Rate e V a (fun x => (W).path j x - P.path j (φ x)) ∧
      Rate e V a (fun x => ((W).point x).1 j - (P.point (φ x)).1 j) := by
  have hp := hφ.mono_left he
  have h₀ : Rate e V a (fun x => (W).ord x - P.ord (φ x)) := by
    refine hs.mul_slow (Rate.const hu v) (.of_forall fun x => ?_)
    change ‖P.ord (φ x)+s x • v-P.ord (φ x)‖ ≤ _
    rw [add_sub_cancel_left,norm_smul]
  intro j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    intro hj
    suffices hh : Rate e V a (fun x => (W).path j x - P.path j (φ x)) by
      exact ⟨hh,hh.exp_move hu ha (hx j hj)⟩
    by_cases hd : L.dep j
    · have ht := h₀.analytic_move hu ha (hy.comp hp) (hg j hd)
      let f := fun t x => (L.coeff j t:ℂ)*(((W).point x).1 t-(P.point (φ x)).1 t)
      have hh : ∀ t,Rate e V a (f t) := by
        intro t
        by_cases hc : L.coeff j t = 0
        · exact .zero (.of_forall fun x => by simp [f,hc])
        have hv := (L.coeff_le_child hc).trans_lt (L.child_lt hd)
        exact (ih _ hv (hv.le.trans hj)).2.affine_scale hu _
      refine ((Rate.summed hu Finset.univ (fun j _ => hh j)).add ht hu).congr ?_
      filter_upwards [(h'.log_dep hd).filter_mono he,hp.eventually (h.log_dep hd)] with x h1 h2
      rw [h1,h2]
      simp only [f,mul_sub,Finset.sum_sub_distrib];abel
    exact .zero (.of_forall fun x => sub_eq_zero.mpr (L.free_path_independent _ _ _ _ hd))

end Hilbert16.Flags.Layout.TargetFamily
