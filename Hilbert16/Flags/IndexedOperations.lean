module

public import Hilbert16.Flags.IndexedJets

@[expose] public section

/-! Product and chain rules with variable formulas and subexponential losses. -/

noncomputable section
open Function Filter Topology
namespace Hilbert16.Implicit.Indexed.Jets
open Reexpansion (read derivative compose Near Agrees)
variable {ι : Type*} {l : Filter ι}
variable {X E F G : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {D : Budget l} {x y : ι → X} {k : ℕ} {f g h j : ι → X → E} {u v : ι → X → F}

theorem add (hf : Jets D x y k f g) (hh : Jets D x y k h j) :
    Jets D x y k (fun w z => f w z + h w z) (fun w z => g w z + j w z) := by
  induction k generalizing E with
  | zero => exact hf.value.add hh.value D.large
  | succ k ih =>
    refine construct (hf.1.add hh.1 D.large) ?_ ?_ (ih hf.2.2.2 hh.2.2.2)
    · filter_upwards [hf.2.1, hh.2.1] with i h₁ h₂
      filter_upwards [h₁,h₂] with z h₁ h₂
      exact h₁.hasFDerivAt.add h₂.hasFDerivAt
    · filter_upwards [hf.2.2.1, hh.2.2.1] with i h₁ h₂
      filter_upwards [h₁,h₂] with z h₁ h₂
      exact h₁.hasFDerivAt.add h₂.hasFDerivAt

theorem linear (hf : Jets D x y k f g) (L : E →L[ℝ] F) :
    Jets D x y k (fun w z => L (f w z)) (fun w z => L (g w z)) := by
  induction k generalizing E F with
  | zero => exact hf.value.linear D.large L
  | succ k ih =>
    refine construct (hf.1.linear D.large L) ?_ ?_ (ih hf.2.2.2 (ContinuousLinearMap.compL ℝ X E F L))
    · exact hf.2.1.mono fun i hi => hi.mono fun z hz => L.hasFDerivAt.comp z hz.hasFDerivAt
    · exact hf.2.2.1.mono fun i hi => hi.mono fun z hz => L.hasFDerivAt.comp z hz.hasFDerivAt

theorem neg (hf : Jets D x y k f g) :
    Jets D x y k (fun w z => -f w z) (fun w z => -g w z) :=
  hf.linear (-ContinuousLinearMap.id ℝ E)

theorem sub {h j : ι → X → E} (hf : Jets D x y k f g) (hh : Jets D x y k h j) :
    Jets D x y k (fun w z => f w z - h w z) (fun w z => g w z - j w z) := by
  simpa only [sub_eq_add_neg] using hf.add (hh.neg)

theorem bilin (hf : Jets D x y k f g) (hv : Jets D x y k u v)
    (L : E →L[ℝ] F →L[ℝ] G) :
    Jets D x y k (fun w z => L (f w z) (u w z)) (fun w z => L (g w z) (v w z)) := by
  induction k generalizing E F G with
  | zero => exact hf.value.bilin hv.value D.large L
  | succ k ih =>
    have h₁ := ih (hf.lower.linear L) hv.2.2.2 (ContinuousLinearMap.compL ℝ X F G)
    have h₂ := ih (hv.lower.linear L.flip) hf.2.2.2 (ContinuousLinearMap.compL ℝ X E G)
    refine construct (hf.1.bilin hv.1 D.large L) ?_ ?_ (h₁.add h₂)
    · filter_upwards [hf.2.1,hv.2.1] with i h₁ h₂
      filter_upwards [h₁,h₂] with z hz hw
      exact (L.hasFDerivAt.comp z hz.hasFDerivAt).clm_apply hw.hasFDerivAt
    · filter_upwards [hf.2.2.1,hv.2.2.1] with i h₁ h₂
      filter_upwards [h₁,h₂] with z hz hw
      exact (L.hasFDerivAt.comp z hz.hasFDerivAt).clm_apply hw.hasFDerivAt

theorem clmComp {b c : ι → X → F →L[ℝ] G} {h j : ι → X → E →L[ℝ] F}
    (hb : Jets D x y k b c) (hh : Jets D x y k h j) :
    Jets D x y k (fun w z => (b w z).comp (h w z)) (fun w z => (c w z).comp (j w z)) :=
  hb.bilin hh (ContinuousLinearMap.compL ℝ E F G)

theorem clmProd {b c : ι → X → E →L[ℝ] F} {h j : ι → X → E →L[ℝ] G}
    (hb : Jets D x y k b c) (hh : Jets D x y k h j) :
    Jets D x y k (fun w z => (b w z).prod (h w z)) (fun w z => (c w z).prod (j w z)) := by
  let i := ContinuousLinearMap.inl ℝ F G
  let j' := ContinuousLinearMap.inr ℝ F G
  have he (b : ι → X → E →L[ℝ] F) (h : ι → X → E →L[ℝ] G) :
      (fun w z => (b w z).prod (h w z)) = fun w z => i.comp (b w z) + j'.comp (h w z) := by
    funext w z
    ext t <;> simp [i,j']
  rw [he,he]
  exact ((const i).clmComp hb).add ((const j').clmComp hh)

private theorem chain {b : ι → E → F} (hb : Near l (read f x) b) (hf : Near l x f) :
    ∀ᶠ i in l, ∀ᶠ z in 𝓝 (x i),
      HasFDerivAt (b i ∘ f i) ((fderiv ℝ (b i) (f i z)).comp (fderiv ℝ (f i) z)) z := by
  filter_upwards [hb,hf] with i h₁ h₂
  have hd : DifferentiableAt ℝ (f i) (x i) := h₂.self_of_nhds
  filter_upwards [hd.continuousAt.eventually h₁,h₂] with z hz hw
  exact hz.hasFDerivAt.comp z hw.hasFDerivAt

/-- No growth estimate is needed on the argument values. -/
theorem comp_succ {b c : ι → E → F} (hb : Jets D (read f x) (read g y) (k+1) b c)
    (hf : Near l x f) (hg : Near l y g)
    (hd : Jets D x y k (derivative f) (derivative g)) :
    Jets D x y (k+1) (compose b f) (compose c g) := by
  induction k generalizing F with
  | zero =>
    have h : Jets D x y 0 (compose (derivative b) f) (compose (derivative c) g) := hb.2.2.2
    exact construct hb.1 (chain hb.2.1 hf) (chain hb.2.2.1 hg) (h.clmComp hd)
  | succ k ih =>
    have h := ih hb.2.2.2 hd.lower
    exact construct hb.1 (chain hb.2.1 hf) (chain hb.2.2.1 hg) (h.clmComp hd)

theorem comp {b c : ι → E → F} (hb : Jets D (read f x) (read g y) k b c)
    (hf : Jets D x y k f g) :
    Jets D x y k (compose b f) (compose c g) := by
  cases k with
  | zero => exact hb
  | succ k => exact hb.comp_succ hf.2.1 hf.2.2.1 hf.2.2.2

end Hilbert16.Implicit.Indexed.Jets
