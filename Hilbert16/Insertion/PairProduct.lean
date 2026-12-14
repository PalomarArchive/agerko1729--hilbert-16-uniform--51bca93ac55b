module

public import Hilbert16.Insertion.JetGap

@[expose] public section

/-! Bilinear calculus with specified input orders and a common
relative order of accuracy. -/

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

namespace PairRate
variable {f g p q : V → E} {u v : V → F} (hu : Tendsto U l atTop)

theorem construct {df dg : V → V →L[ℝ] E}
    (hl : JetRate l U x 0 (k+1) a f) (hr : JetRate l U y 0 (k+1) a g)
    (hv : Rate l U (a+b) (fun i => f (x i) - g (y i)))
    (hf : ∀ᶠ i in l, ∀ᶠ z in 𝓝 (x i), HasFDerivAt f (df z) z)
    (hg : ∀ᶠ i in l, ∀ᶠ z in 𝓝 (y i), HasFDerivAt g (dg z) z)
    (hd : PairRate l U x y k a b df dg) : PairRate l U x y (k+1) a b f g :=
  ⟨hl,hr,hv,hd.gap.congr (NearDiff.has hf).2 (NearDiff.has hg).2⟩

include hu
theorem linear (h : PairRate l U x y k a b f g) (A : E →L[ℝ] F) :
    PairRate l U x y k a b (A ∘ f) (A ∘ g) := by
  induction k generalizing E F with
  | zero => exact ⟨h.left.linear hu A,h.right.linear hu A,
      (h.gap.value.linear hu A).congr (Eventually.of_forall fun i => A.map_sub _ _)⟩
  | succ k ih =>
    refine construct (h.left.linear hu A) (h.right.linear hu A) (ih h.lower A).gap.value ?_ ?_
      (ih h.diff (ContinuousLinearMap.compL ℝ V E F A))
    · exact h.left.2.1.mono fun _ hi => hi.mono fun z hz => A.hasFDerivAt.comp z hz.hasFDerivAt
    · exact h.right.2.1.mono fun _ hi => hi.mono fun z hz => A.hasFDerivAt.comp z hz.hasFDerivAt

theorem add (h : PairRate l U x y k a b f g) (t : PairRate l U x y k a b p q) :
    PairRate l U x y k a b (f+p) (g+q) := by
  induction k generalizing E with
  | zero =>
    exact ⟨h.left.add t.left hu,h.right.add t.right hu,
      (h.gap.value.add t.gap.value hu).congr (Eventually.of_forall fun _ => by dsimp; abel)⟩
  | succ k ih =>
    refine construct (h.left.add t.left hu) (h.right.add t.right hu) (ih h.lower t.lower).gap.value ?_ ?_ (ih h.diff t.diff)
    · exact (h.left.2.1.and t.left.2.1).mono fun _ hi => (hi.1.and hi.2).mono fun _ hz => hz.1.hasFDerivAt.add hz.2.hasFDerivAt
    · exact (h.right.2.1.and t.right.2.1).mono fun _ hi => (hi.1.and hi.2).mono fun _ hz => hz.1.hasFDerivAt.add hz.2.hasFDerivAt

theorem bilin (h : PairRate l U x y k a b f g) (t : PairRate l U x y k c b u v)
    (A : E →L[ℝ] F →L[ℝ] G) : PairRate l U x y k (a+c) b (fun z => A (f z) (u z)) (fun z => A (g z) (v z)) := by
  induction k generalizing E F G a c with
  | zero =>
    have h₁ := (h.gap.value.linear hu A).apply t.left.value
    have h₂ := (h.right.value.linear hu A).apply t.gap.value
    rw [add_right_comm a b c] at h₁
    rw [← add_assoc] at h₂
    exact ⟨h.left.bilin t.left hu A,h.right.bilin t.right hu A,
      (h₁.add h₂ hu).congr (Eventually.of_forall fun _ => by simp)⟩
  | succ k ih =>
    have h₁ := ih (h.lower.linear hu A) t.diff (ContinuousLinearMap.compL ℝ V F G)
    have h₂ := ih (t.lower.linear hu A.flip) h.diff (ContinuousLinearMap.compL ℝ V E G)
    rw [add_comm c a] at h₂
    refine construct (h.left.bilin t.left hu A) (h.right.bilin t.right hu A)
      (ih h.lower t.lower A).gap.value ?_ ?_ (h₁.add hu h₂)
    · filter_upwards [h.left.2.1,t.left.2.1] with i hi hj
      filter_upwards [hi,hj] with z hz hw
      exact (A.hasFDerivAt.comp z hz.hasFDerivAt).clm_apply hw.hasFDerivAt
    · filter_upwards [h.right.2.1,t.right.2.1] with i hi hj
      filter_upwards [hi,hj] with z hz hw
      exact (A.hasFDerivAt.comp z hz.hasFDerivAt).clm_apply hw.hasFDerivAt

end PairRate

end Hilbert16.Insertion
