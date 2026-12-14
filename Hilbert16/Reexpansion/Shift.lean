module

public import Hilbert16.Reexpansion.Comparison

@[expose] public section

/-!
# Changing the evaluation points (§§8.26, 8.31)

The point correction consumes one derivative on the short
segment. Neither the point itself nor the magnitude of the
unchanged free coordinates needs a power bound.
-/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Reexpansion
open Elimination
variable {ι : Type*} {l : Filter ι}
variable {X E : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {D : Floor l} {x y : ι → X} {k : ℕ} {f g : ι → X → E}

def Step (D : Floor l) (x y : ι → X) (g : ι → X → E) : Prop :=
  ∃ C : ι → ℝ, D.Moderate C ∧ ∀ᶠ i in l, ∀ z ∈ segment ℝ (x i) (y i),
    DifferentiableAt ℝ (g i) z ∧ ‖derivative g i z‖ ≤ C i

def Steps (D : Floor l) (x y : ι → X) (k : ℕ)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (g : ι → X → Y) : Prop :=
  match k with
  | 0 => Step D x y g
  | n+1 => Step D x y g ∧ Near l y g ∧ Steps D x y n (derivative g)

theorem Step.move (h : Step D x y g) (he : D.Negligible (fun i => x i - y i)) :
    D.Negligible (fun i => g i (x i) - g i (y i)) := by
  obtain ⟨C,hc,h⟩ := h
  refine he.product hc ?_
  filter_upwards [h] with i hi
  have hu := (convex_segment (x i) (y i)).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hi z hz).1) (fun z hz => (hi z hz).2)
    (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _)
  exact hu.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)).trans_eq (mul_comm _ _))

theorem Jets.move (he : D.Negligible (fun i => x i - y i)) (h : Jets D x x k f g)
    (hs : Steps D x y k g) : Jets D x y k f g := by
  have hv {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f g : ι → X → Y}
      (h : Compared D (read f x) (read g x)) (hs : Step D x y g) :
      Compared D (read f x) (read g y) := h.trans ⟨h.right,hs.move he⟩
  induction k generalizing E with
  | zero => exact hv h hs
  | succ k ih => exact ⟨hv h.1 hs.1,h.2.1,hs.2.1,ih h.2.2.2 hs.2.2⟩

variable {K L : ι → X × E → E} {s t : ι → X → E}

/-- The local inverse bound is measured at the two actual
roots. This is also valid with a varying Newton inverse. -/
def PairBound (D : Floor l) (x : ι → X) (L : ι → X × E → E) (s t : ι → X → E) : Prop :=
  ∃ C : ι → ℝ, D.Moderate C ∧ ∀ᶠ i in l,
    ‖s i (x i) - t i (x i)‖ ≤ ‖L i (x i,s i (x i)) - L i (x i,t i (x i))‖ * ‖C i‖

theorem root_compare [CompleteSpace E] (hs : Solved D x K s) (ht : Solved D x L t)
    (hv : D.Moderate (read s x)) (hb : PairBound D x L s t)
    (he : Jets D (read (graph s) x) (read (graph s) x) (k+1) K L)
    (hd : Steps D (read (graph s) x) (read (graph t) x) k (derivative L)) :
    Jets D x x (k+1) s t := by
  obtain ⟨C,hc,hb⟩ := hb
  have hh : D.Negligible (fun i => s i (x i) - t i (x i)) := by
    apply he.1.error.product hc
    filter_upwards [hb,hs.regular,ht.regular] with i hi hs ht
    have he := hs.self_of_nhds.eqn.self_of_nhds
    have hh := ht.self_of_nhds.eqn.self_of_nhds
    simpa only [read,graph,Implicit.graph,he,hh,sub_zero,zero_sub,norm_neg] using hi
  have ha : D.Negligible (fun i => read (graph s) x i - read (graph t) x i) :=
    hh.of_le (Eventually.of_forall fun i => by simp [read,graph,Implicit.graph,Prod.norm_def])
  exact Jets.implicit hs ht ⟨hv,hh⟩ (Jets.move ha he.2.2.2 hd)

end Hilbert16.Reexpansion
