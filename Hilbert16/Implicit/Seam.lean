module

public import Hilbert16.Implicit.Wirtinger
public import Hilbert16.Implicit.Tube

@[expose] public section

/-!
# Root comparison at a seam (§6.30(ii))

The equations can be compared at one common point for each input.
A bound on one further derivative along the segment pays for
moving that point to the neighbouring root.
-/

noncomputable section
open Filter Function Set Topology
open scoped NNReal
namespace Hilbert16.Implicit
variable {ι : Type*}
variable {P E : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {l : Filter ι} {U : ι → ℝ} {a : ℝ} {x y : ι → P} {k : ℕ}
  {f g : P → E}

/-- A subexponential derivative bound on the segment. -/
def StepBound (l : Filter ι) (U : ι → ℝ) (x y : ι → P) (g : P → E) :=
  ∀ d : ℝ, d < 0 → ∀ᶠ i in l, ∀ z ∈ segment ℝ (x i) (y i),
    DifferentiableAt ℝ g z ∧ ‖fderiv ℝ g z‖ ≤ Real.exp (-d*U i)

def Steps (l : Filter ι) (U : ι → ℝ) (x y : ι → P) (n : ℕ)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (g : P → Y) : Prop :=
  match n with
  | 0 => StepBound l U x y g
  | k+1 => StepBound l U x y g ∧ Steps l U x y k (fderiv ℝ g)

theorem StepBound.rate (h : StepBound l U x y g) (hxy : Rate l U a (fun i => x i - y i)) :
    Rate l U a (fun i => g (x i) - g (y i)) := by
  intro d hd
  obtain ⟨b,hb,hb'⟩ := exists_between hd
  filter_upwards [h (d-b) (sub_neg.mpr hb),hxy b hb'] with i hi hxy
  have he := (convex_segment (x i) (y i)).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hi z hz).1) (fun z hz => (hi z hz).2)
    (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _)
  refine (he.trans (mul_le_mul_of_nonneg_left hxy (by positivity))).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

theorem Jets.move (hU : Tendsto U l atTop) (hxy : Rate l U a (fun i => x i - y i))
    (hh : Jets l U a x x k f g) (hg : Jets l U a y y k g g) (hd : Steps l U x y k g) :
    Jets l U a x y k f g := by
  have val {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f g : P → Y}
      (h : Compared l U a (f ∘ x) (g ∘ x)) (hg : Rate l U 0 (g ∘ y))
      (hd : StepBound l U x y g) : Compared l U a (f ∘ x) (g ∘ y) :=
    ⟨h.left,hg,(h.diff.add (hd.rate hxy) hU).congr
      (Eventually.of_forall fun _ => sub_add_sub_cancel _ _ _)⟩
  induction k generalizing E with
  | zero => exact val hh.value hg.value.right hd
  | succ k ih =>
    exact ⟨val hh.1 hg.1.right hd.1,hh.2.1,hg.2.2.1,ih hh.2.2.2 hg.2.2.2 hd.2⟩

variable {K L : P × E → E} {s t : P → E} {A : E →L[ℝ] E} {θ : ℝ≥0}

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem root_distance (hU : Tendsto U l atTop)
    (hb : ∀ᶠ i in l, ∃ T, Trial (fun v => L (x i,v)) A θ T ∧ s (x i) ∈ T ∧ t (x i) ∈ T)
    (hz : ∀ᶠ i in l, K (x i,s (x i)) = 0 ∧ L (x i,t (x i)) = 0)
    (hd : Rate l U a (fun i => K (x i,s (x i)) - L (x i,s (x i)))) :
    Rate l U a (fun i => s (x i) - t (x i)) := by
  have hc := Rate.const hU (‖A‖ / (1-(θ:ℝ)))
  rw [← zero_add a]
  refine hc.product hd ?_
  filter_upwards [hb,hz] with i hb hz
  obtain ⟨T,ht,hs,hu⟩ := hb
  have he := ht.distance hs hu
  have hnon : 0 ≤ ‖A‖ / (1-(θ:ℝ)) := div_nonneg (norm_nonneg _) ht.gap.le
  simpa only [hz.1,hz.2,dist_eq_norm,sub_zero,zero_sub,norm_neg,Real.norm_eq_abs,
    abs_of_nonneg hnon] using he

theorem seam_jets [CompleteSpace E] (hU : Tendsto U l atTop)
    (hb : ∀ᶠ i in l, ∃ T, Trial (fun v => L (x i,v)) A θ T ∧ s (x i) ∈ T ∧ t (x i) ∈ T)
    (hs : RegularAlong l U x K s) (ht : RegularAlong l U x L t)
    (h₀ : Rate l U 0 (s ∘ x)) (h₁ : Rate l U 0 (t ∘ x))
    (he : Jets l U a (graph s ∘ x) (graph s ∘ x) (k+1) K L)
    (hl : Jets l U a (graph t ∘ x) (graph t ∘ x) k (fderiv ℝ L) (fderiv ℝ L))
    (hd : Steps l U (graph s ∘ x) (graph t ∘ x) k (fderiv ℝ L)) :
    Jets l U a x x (k+1) s t := by
  have hz : ∀ᶠ i in l, K (x i,s (x i)) = 0 ∧ L (x i,t (x i)) = 0 := by
    filter_upwards [hs.regular,ht.regular] with i hi hj
    exact ⟨hi.self_of_nhds.eqn.self_of_nhds,hj.self_of_nhds.eqn.self_of_nhds⟩
  have h := root_distance hU hb hz he.1.diff
  have hxy : Rate l U a (fun i => (graph s ∘ x) i - (graph t ∘ x) i) :=
    h.of_le (Eventually.of_forall fun i => by simp [graph,Prod.norm_def])
  exact Jets.implicit hU hs ht ⟨h₀,h₁,h⟩ (Jets.move hU hxy he.2.2.2 hl hd)

end Hilbert16.Implicit
