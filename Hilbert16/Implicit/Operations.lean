module

public import Hilbert16.Implicit.Jets

@[expose] public section

/-! Product and chain rules for comparison through a given order. -/

noncomputable section
open Function Filter Topology
namespace Hilbert16.Implicit

variable {ι : Type*}
variable {X E F G : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {l : Filter ι} {U : ι → ℝ} {a : ℝ} {x y : ι → X} {k : ℕ}
  {f g : X → E} {u v : X → F}

namespace Jets

theorem neg (hf : Jets l U a x y k f g) (hU : Tendsto U l atTop) :
    Jets l U a x y k (fun z => -f z) (fun z => -g z) :=
  hf.linear hU (-ContinuousLinearMap.id ℝ E)

theorem sub {h j : X → E} (hf : Jets l U a x y k f g) (hh : Jets l U a x y k h j)
    (hU : Tendsto U l atTop) : Jets l U a x y k (fun z => f z - h z) (fun z => g z - j z) := by
  simpa only [sub_eq_add_neg] using hf.add (hh.neg hU) hU

theorem bilin (hf : Jets l U a x y k f g) (hv : Jets l U a x y k u v)
    (hU : Tendsto U l atTop) (L : E →L[ℝ] F →L[ℝ] G) :
    Jets l U a x y k (fun z => L (f z) (u z)) (fun z => L (g z) (v z)) := by
  induction k generalizing E F G with
  | zero => exact hf.value.bilin hv.value hU L
  | succ k ih =>
    have h₁ := ih (hf.lower.linear hU L) hv.2.2.2 (ContinuousLinearMap.compL ℝ X F G)
    have h₂ := ih (hv.lower.linear hU L.flip) hf.2.2.2 (ContinuousLinearMap.compL ℝ X E G)
    refine construct (hf.1.bilin hv.1 hU L) ?_ ?_ (h₁.add h₂ hU)
    · filter_upwards [hf.2.1,hv.2.1] with i h₁ h₂
      filter_upwards [h₁,h₂] with z hz hw
      exact (L.hasFDerivAt.comp z hz.hasFDerivAt).clm_apply hw.hasFDerivAt
    · filter_upwards [hf.2.2.1,hv.2.2.1] with i h₁ h₂
      filter_upwards [h₁,h₂] with z hz hw
      exact (L.hasFDerivAt.comp z hz.hasFDerivAt).clm_apply hw.hasFDerivAt

theorem clmComp {b c : X → F →L[ℝ] G} {h j : X → E →L[ℝ] F}
    (hb : Jets l U a x y k b c) (hh : Jets l U a x y k h j) (hU : Tendsto U l atTop) :
    Jets l U a x y k (fun z => (b z).comp (h z)) (fun z => (c z).comp (j z)) :=
  hb.bilin hh hU (ContinuousLinearMap.compL ℝ E F G)

theorem clmProd {b c : X → E →L[ℝ] F} {h j : X → E →L[ℝ] G}
    (hb : Jets l U a x y k b c) (hh : Jets l U a x y k h j) (hU : Tendsto U l atTop) :
    Jets l U a x y k (fun z => (b z).prod (h z)) (fun z => (c z).prod (j z)) := by
  let i := ContinuousLinearMap.inl ℝ F G
  let j' := ContinuousLinearMap.inr ℝ F G
  have he (b : X → E →L[ℝ] F) (h : X → E →L[ℝ] G) :
      (fun z => (b z).prod (h z)) = fun z => i.comp (b z) + j'.comp (h z) := by
    funext z
    ext t <;> simp [i,j']
  rw [he,he]
  exact ((const hU i).clmComp hb hU).add ((const hU j').clmComp hh hU) hU

private theorem chain {b : E → F} (hb : NearDiff l (f ∘ x) b) (hf : NearDiff l x f) :
    ∀ᶠ i in l, ∀ᶠ z in 𝓝 (x i),
      HasFDerivAt (b ∘ f) ((fderiv ℝ b (f z)).comp (fderiv ℝ f z)) z := by
  filter_upwards [hb,hf] with i h₁ h₂
  have hd : DifferentiableAt ℝ f (x i) := h₂.self_of_nhds
  filter_upwards [hd.continuousAt.eventually h₁,h₂] with z hz hw
  exact hz.hasFDerivAt.comp z hw.hasFDerivAt

/-- No growth estimate is needed on the argument values. -/
theorem comp_succ {b c : E → F} (hb : Jets l U a (f ∘ x) (g ∘ y) (k+1) b c)
    (hf : NearDiff l x f) (hg : NearDiff l y g)
    (hd : Jets l U a x y k (fderiv ℝ f) (fderiv ℝ g)) (hU : Tendsto U l atTop) :
    Jets l U a x y (k+1) (b ∘ f) (c ∘ g) := by
  induction k generalizing F with
  | zero =>
    have h : Jets l U a x y 0 (fderiv ℝ b ∘ f) (fderiv ℝ c ∘ g) := hb.2.2.2
    exact construct hb.1 (chain hb.2.1 hf) (chain hb.2.2.1 hg) (h.clmComp hd hU)
  | succ k ih =>
    have h := ih hb.2.2.2 hd.lower
    exact construct hb.1 (chain hb.2.1 hf) (chain hb.2.2.1 hg) (h.clmComp hd hU)

theorem comp {b c : E → F} (hb : Jets l U a (f ∘ x) (g ∘ y) k b c)
    (hf : Jets l U a x y k f g) (hU : Tendsto U l atTop) :
    Jets l U a x y k (b ∘ f) (c ∘ g) := by
  cases k with
  | zero => exact hb
  | succ k => exact hb.comp_succ hf.2.1 hf.2.2.1 hf.2.2.2 hU

end Jets
end Hilbert16.Implicit
