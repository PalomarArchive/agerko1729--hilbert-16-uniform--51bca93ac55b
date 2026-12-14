module

public import Hilbert16.Implicit.Loss

@[expose] public section

/-! Comparing neighbouring determinations with rate a. -/

noncomputable section
open Filter Function Topology
namespace Hilbert16.Implicit

variable {ι : Type*} {E F G : Type}
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]

/-- Both quantities have subexponential growth. Their difference
decays at every rate smaller than a. -/
structure Compared (l : Filter ι) (U : ι → ℝ) (a : ℝ) (f g : ι → E) : Prop where
  left : Rate l U 0 f
  right : Rate l U 0 g
  diff : Rate l U a (fun i => f i - g i)

namespace Compared
variable {l : Filter ι} {U : ι → ℝ} {a : ℝ} {f g h k : ι → E}

theorem same (hf : Rate l U 0 f) : Compared l U a f f :=
  ⟨hf,hf,Rate.zero (Eventually.of_forall fun _ => sub_self _)⟩

theorem const (hU : Tendsto U l atTop) (c : E) : Compared l U a (fun _ => c) (fun _ => c) :=
  same (Rate.const hU c)

theorem of_zero (ha : 0 ≤ a) (hf : Rate l U a f) : Compared l U a f (fun _ => 0) :=
  ⟨hf.weaken ha,Rate.zero (Eventually.of_forall fun _ => rfl),by simpa only [sub_zero] using hf⟩

theorem congr (hf : Compared l U a f g) (hh : f =ᶠ[l] h) (hk : g =ᶠ[l] k) :
    Compared l U a h k :=
  ⟨hf.left.congr hh,hf.right.congr hk,hf.diff.congr (hh.sub hk)⟩

theorem add (hf : Compared l U a f g) (hh : Compared l U a h k) (hU : Tendsto U l atTop) :
    Compared l U a (fun i => f i + h i) (fun i => g i + k i) := by
  refine ⟨hf.left.add hh.left hU,hf.right.add hh.right hU,?_⟩
  exact (hf.diff.add hh.diff hU).congr (Eventually.of_forall fun i => by dsimp; abel)

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]

theorem linear (hf : Compared l U a f g) (hU : Tendsto U l atTop) (L : E →L[ℝ] F) :
    Compared l U a (L ∘ f) (L ∘ g) :=
  ⟨hf.left.linear hU L,hf.right.linear hU L,
    (hf.diff.linear hU L).congr (Eventually.of_forall fun _ => L.map_sub _ _)⟩

theorem apply {A B : ι → E →L[ℝ] F} (hA : Compared l U a A B) (hf : Compared l U a f g)
    (hU : Tendsto U l atTop) :
    Compared l U a (fun i => A i (f i)) (fun i => B i (g i)) := by
  have h₁ := hA.diff.apply hf.left
  have h₂ := hA.right.apply hf.diff
  rw [add_zero] at h₁
  rw [zero_add] at h₂
  refine ⟨by simpa only [add_zero] using hA.left.apply hf.left,
    by simpa only [add_zero] using hA.right.apply hf.right,?_⟩
  exact (h₁.add h₂ hU).congr (Eventually.of_forall fun i => by simp)

theorem bilin {v w : ι → F} (hf : Compared l U a f g) (hv : Compared l U a v w)
    (hU : Tendsto U l atTop) (L : E →L[ℝ] F →L[ℝ] G) :
    Compared l U a (fun i => L (f i) (v i)) (fun i => L (g i) (w i)) :=
  (hf.linear hU L).apply hv hU

end Compared
end Hilbert16.Implicit
