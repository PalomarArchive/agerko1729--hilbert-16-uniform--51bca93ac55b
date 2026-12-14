module

public import Hilbert16.Insertion.MatchedSolve

@[expose] public section

/-! Change of reference points and affine variables for the
ordinary derivative comparisons. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Implicit
variable {V E F G : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {ι : Type*} {l : Filter ι} {x y : ι → V} {U : ι → ℝ} {k : ℕ} {a b c d : ℝ}

variable {f g : V → E} {p q : ι → V} {r s : E → F} (hu : Tendsto U l atTop)

theorem jets_points (h : Jets l U a x y k f g) (hx : x =ᶠ[l] p) (hy : y =ᶠ[l] q) :
    Jets l U a p q k f g := by
  induction k generalizing E with
  | zero => exact h.value.congr (hx.fun_comp f) (hy.fun_comp g)
  | succ k ih => exact ⟨(ih h.lower).value,(hx.and h.2.1).mono fun _ h => h.1 ▸ h.2,
       (hy.and h.2.2.1).mono fun _ h => h.1 ▸ h.2,ih h.2.2.2⟩

theorem jets_same (h : JetRate l U x 0 k 0 f) : Jets l U a x x k f f :=
  PairRate.jets ⟨h,h,JetGap.equal _⟩

include hu in
theorem jets_along (h : Jets l U a (f ∘ x) (g ∘ y) k r s)
    (hf : NearDiff l x f) (hg : NearDiff l y g) (hd : Jets l U a x y k (fderiv ℝ f) (fderiv ℝ g)) :
    Jets l U a x y k (r ∘ f) (s ∘ g) := by
  cases k with
  | zero => exact h
  | succ k => exact h.comp_succ hf hg hd.lower hu

include hu in
theorem jets_affine (h : Jets l U a (f ∘ x) (f ∘ y) k r s) (L : V →L[ℝ] E) (he : ∀ z, HasFDerivAt f L z) :
    Jets l U a x y k (r ∘ f) (s ∘ f) := by
  have hf (z : ι → V) : NearDiff l z f := Eventually.of_forall fun _ => Eventually.of_forall fun z => (he z).differentiableAt
  refine jets_along hu h (hf _) (hf _) ?_
  rw [show fderiv ℝ f = fun _ => L from funext fun z => (he z).fderiv]
  exact Jets.const hu L

include hu in
theorem jets_of_error (ha : 0 ≤ a) (h : JetRate l U x 0 k a (f-g)) (hf : JetRate l U x 0 k 0 f) :
    Jets l U a x x k f g := by
  have hs := ((jets_same (a := a) hf).add ((jets_symm (h.jets ha)).neg hu) hu)
  refine hs.congr (Eventually.of_forall fun _ => Eventually.of_forall fun _ => by simp)
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ => by simp)

theorem Core.axial_bound {l : Filter V} {f : V → ℝ} (h : Core l f) (v : V) (k : ℕ) :
    ∃ b, ∀ᶠ z in l, ‖axial f k v z‖ ≤ b := by
  induction k generalizing f with
  | zero => simpa only [axial_zero] using h.value
  | succ k ih =>
    obtain ⟨b,hb⟩ := ih (h.diff.map (ContinuousLinearMap.apply ℝ ℝ v))
    refine ⟨b,?_⟩
    filter_upwards [hb,h.analytic] with z hb ha
    rw [axial_diff (ha.eventually_analyticAt.mono fun _ hz => hz.differentiableAt)]
    exact hb

end Hilbert16.Insertion
