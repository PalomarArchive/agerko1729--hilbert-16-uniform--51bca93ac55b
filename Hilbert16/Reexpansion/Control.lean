module

public import Hilbert16.Reexpansion.Depth

@[expose] public section

/-!
# Errors of arbitrarily prescribed power order

In the iterated depth and anchor filter, negligible error means
that for each prescribed power, every sufficiently high depth
works. The output estimates can have different thresholds.
-/

noncomputable section
open Filter Set Function Topology
namespace Hilbert16.Elimination.Floor
variable {ι : Type*} {l : Filter ι} {D : Floor l}
  {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] {f g : ι → E}

theorem Negligible.moderate (h : D.Negligible f) : D.Moderate f :=
  moderate_of_bounded (B := 1) (by simpa using h 0)

theorem negligible_of_zero (h : ∀ᶠ i in l, f i = 0) : D.Negligible f := by
  intro k
  filter_upwards [h,D.pos] with i hi hp
  rw [hi,norm_zero]
  positivity

theorem Negligible.of_le {g : ι → F} (h : D.Negligible f) (he : ∀ᶠ i in l, ‖g i‖ ≤ ‖f i‖) :
    D.Negligible g := fun k => (he.and (h k)).mono fun _ hi => hi.1.trans hi.2

theorem Negligible.neg (h : D.Negligible f) : D.Negligible (fun i => -f i) :=
  h.of_le (Eventually.of_forall fun _ => (norm_neg _).le)

theorem Negligible.add (h : D.Negligible f) (k : D.Negligible g) :
    D.Negligible (fun i => f i + g i) := by
  intro n
  filter_upwards [D.pos,D.zero.eventually (eventually_le_nhds (by norm_num : (0:ℝ) < 1/2)),
    h (n+1),k (n+1)] with i hp ht hf hg
  apply (norm_add_le _ _).trans ((add_le_add hf hg).trans ?_)
  rw [pow_succ,← mul_add]
  exact mul_le_of_le_one_right (pow_nonneg hp.le _) (by linarith)

theorem Moderate.neg (h : D.Moderate f) : D.Moderate (fun i => -f i) :=
  h.of_le (Eventually.of_forall fun _ => (norm_neg _).le)

end Hilbert16.Elimination.Floor

namespace Hilbert16.Reexpansion
open Elimination
variable {ι : Type*} {l : Filter ι}
  {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]

structure Compared (D : Floor l) (f g : ι → E) : Prop where
  bound : D.Moderate f
  error : D.Negligible (fun i => f i - g i)

namespace Compared
variable {D : Floor l} {f g u v : ι → E}

theorem right (h : Compared D f g) : D.Moderate g :=
  (h.bound.add h.error.moderate.neg).congr (Eventually.of_forall fun i => by dsimp; abel)

theorem symm (h : Compared D f g) : Compared D g f :=
  ⟨h.right,by simpa only [neg_sub] using h.error.neg⟩

theorem trans (h : Compared D f g) (k : Compared D g u) : Compared D f u :=
  ⟨h.bound,(h.error.add k.error).congr (Eventually.of_forall fun i => by dsimp; abel)⟩

theorem same (hb : D.Moderate f) : Compared D f f :=
  ⟨hb,Floor.negligible_of_zero (Eventually.of_forall fun _ => sub_self _)⟩

theorem const (v : E) : Compared D (fun _ => v) (fun _ => v) := same (Floor.moderate_const v)

theorem congr (h : Compared D f g) (he : f =ᶠ[l] u) (hg : g =ᶠ[l] v) : Compared D u v :=
  ⟨h.bound.congr he,h.error.congr (he.sub hg)⟩

theorem add (h : Compared D f g) (k : Compared D u v) :
    Compared D (fun i => f i+u i) (fun i => g i+v i) :=
  ⟨h.bound.add k.bound,(h.error.add k.error).congr (Eventually.of_forall fun _ => by dsimp; abel)⟩

theorem inverse {R : Type} [NormedRing R] {u v : ι → R} (h : Compared D u v)
    (hu : ∀ᶠ i in l, IsUnit (u i)) (hv : ∀ᶠ i in l, IsUnit (v i))
    (hr : D.Moderate (Ring.inverse ∘ u)) (hs : D.Moderate (Ring.inverse ∘ v)) :
    Compared D (Ring.inverse ∘ u) (Ring.inverse ∘ v) := by
  let t := fun i => Ring.inverse (u i) * (v i - u i)
  have h₁ := h.symm.error.product (z := t) hr (Eventually.of_forall fun _ =>
    (norm_mul_le _ _).trans_eq (mul_comm _ _))
  have h₂ := h₁.product (z := fun i => t i * Ring.inverse (v i)) hs (Eventually.of_forall fun _ =>
    norm_mul_le _ _)
  refine ⟨hr,h₂.congr ?_⟩
  filter_upwards [hu,hv] with i hi hj
  exact (Ring.inverse_sub_inverse (iff_of_true hi hj)).symm

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]

theorem apply {L M : ι → E →L[ℝ] F} (h : Compared D L M) (k : Compared D f g) :
    Compared D (fun i => L i (f i)) (fun i => M i (g i)) := by
  have h₁ := h.error.product (z := fun i => (L i - M i) (f i)) k.bound
    (Eventually.of_forall fun i => (L i-M i).le_opNorm _)
  have h₂ := k.error.product (z := fun i => M i (f i-g i)) h.right
    (Eventually.of_forall fun i => ((M i).le_opNorm _).trans_eq (mul_comm _ _))
  exact ⟨h.bound.apply k.bound,(h₁.add h₂).congr (Eventually.of_forall fun i => by simp)⟩

theorem linear (h : Compared D f g) (L : E →L[ℝ] F) : Compared D (L ∘ f) (L ∘ g) :=
  (const L).apply h

theorem bilin {u v : ι → F} (h : Compared D f g) (k : Compared D u v) (L : E →L[ℝ] F →L[ℝ] G) :
    Compared D (fun i => L (f i) (u i)) (fun i => L (g i) (v i)) := (h.linear L).apply k

end Compared
end Hilbert16.Reexpansion
