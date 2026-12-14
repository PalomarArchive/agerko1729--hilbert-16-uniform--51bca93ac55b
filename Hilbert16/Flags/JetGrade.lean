module

public import Hilbert16.Flags.CompareRoot
public import Hilbert16.Implicit.Jets
public import Mathlib.Topology.Germ

@[expose] public section

/-!
# A decay filtration on finite real jets

Charging a loss ε per derivative permits an increment to have a
strictly positive rate even if the preliminary estimate gives
decay only for its value and subexponential growth for its jets.
After comparison ε is allowed to approach zero.
-/

noncomputable section
open Filter Function Topology
namespace Hilbert16.Flags
open Implicit
variable {ι : Type*} {X E F H : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

def JetRate (l : Filter ι) (U : ι → ℝ) (x : ι → X) (ε : ℝ) (k : ℕ) (a : ℝ)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : X → Y) : Prop :=
  match k with
  | 0 => Rate l U a (f ∘ x)
  | k+1 => Rate l U a (f ∘ x) ∧ NearDiff l x f ∧ JetRate l U x ε k (a-ε) (fderiv ℝ f)

namespace JetRate
variable {l : Filter ι} {U : ι → ℝ} {x : ι → X} {ε a b : ℝ} {k : ℕ}
  {f g : X → E} {v : X → F}

theorem value (h : JetRate l U x ε k a f) : Rate l U a (f ∘ x) := by
  cases k with
  | zero => exact h
  | succ k => exact h.1

theorem lower (h : JetRate l U x ε (k+1) a f) : JetRate l U x ε k a f := by
  induction k generalizing a E with
  | zero => exact h.1
  | succ k ih => exact ⟨h.1,h.2.1,ih h.2.2⟩

theorem weaken (h : JetRate l U x ε k a f) (hb : b ≤ a) : JetRate l U x ε k b f := by
  induction k generalizing a b E with
  | zero => exact h.value.weaken hb
  | succ k ih => exact ⟨h.1.weaken hb,h.2.1,ih h.2.2 (sub_le_sub_right hb _)⟩

theorem charge (h : JetRate l U x 0 k a f) (hε : 0 ≤ ε) : JetRate l U x ε k a f := by
  induction k generalizing a E with
  | zero => exact h
  | succ k ih => exact ⟨h.1,h.2.1,(ih h.2.2).weaken (by linarith)⟩

theorem improve (h : JetRate l U x 0 k 0 f) (hv : Rate l U a (f ∘ x)) (hε : 0 ≤ ε) :
    JetRate l U x ε k (min a ε) f := by
  cases k with
  | zero => exact hv.weaken (min_le_left _ _)
  | succ k =>
    exact ⟨hv.weaken (min_le_left _ _),h.2.1,
      (h.2.2.charge hε).weaken (by linarith [min_le_right a ε])⟩

theorem discharge_aux (N : ℕ) (h : ∀ ε > 0, JetRate l U x ε k (a - N*ε) f) :
    JetRate l U x 0 k a f := by
  induction k generalizing N E with
  | zero =>
    intro d hd
    have hp : 0 < (N:ℝ)+1 := by positivity
    let ε := (a - d) / (N+1)
    have he : 0 < ε := div_pos (sub_pos.mpr hd) hp
    have he' : ε * (N+1) = a-d := div_mul_cancel₀ _ hp.ne'
    exact h ε he d (by linarith)
  | succ k ih =>
    refine ⟨(ih N (fun ε he => (h ε he).lower)).value,(h 1 one_pos).2.1,?_⟩
    rw [sub_zero]
    apply ih (N+1)
    intro ε he
    simpa only [Nat.cast_add,Nat.cast_one,add_mul,one_mul,sub_sub] using (h ε he).2.2

theorem discharge (h : ∀ ε > 0, JetRate l U x ε k a f) : JetRate l U x 0 k a f :=
  discharge_aux 0 (by simpa using h)

theorem congr (hf : JetRate l U x ε k a f) (he : NearEq l x f g) :
    JetRate l U x ε k a g := by
  induction k generalizing E a with
  | zero => exact hf.value.congr (he.mono fun _ hi => hi.eq_of_nhds)
  | succ k ih =>
    exact ⟨hf.1.congr (he.mono fun _ hi => hi.eq_of_nhds),hf.2.1.congr he,ih hf.2.2 he.deriv⟩

theorem construct {df : X → X →L[ℝ] E} (hv : Rate l U a (f ∘ x))
    (hf : ∀ᶠ i in l, ∀ᶠ z in 𝓝 (x i), HasFDerivAt f (df z) z)
    (hd : JetRate l U x ε k (a-ε) df) : JetRate l U x ε (k+1) a f :=
  ⟨hv,(NearDiff.has hf).1,hd.congr (NearDiff.has hf).2⟩

theorem zero : JetRate l U x ε k a (fun _ => (0 : E)) := by
  induction k generalizing E a with
  | zero => exact Rate.zero (Eventually.of_forall fun _ => rfl)
  | succ k ih =>
    exact construct (Rate.zero (Eventually.of_forall fun _ => rfl))
      (Eventually.of_forall fun _ => Eventually.of_forall fun z => hasFDerivAt_const 0 z) ih

theorem const (hU : Tendsto U l atTop) (c : E) : JetRate l U x ε k 0 (fun _ => c) := by
  cases k with
  | zero => exact Rate.const hU c
  | succ k =>
    exact construct (Rate.const hU c)
      (Eventually.of_forall fun _ => Eventually.of_forall fun z => hasFDerivAt_const c z) zero

theorem add (hf : JetRate l U x ε k a f) (hg : JetRate l U x ε k a g)
    (hU : Tendsto U l atTop) : JetRate l U x ε k a (fun z => f z + g z) := by
  induction k generalizing E a with
  | zero => exact hf.value.add hg.value hU
  | succ k ih =>
    refine construct (hf.1.add hg.1 hU) ?_ (ih hf.2.2 hg.2.2)
    filter_upwards [hf.2.1,hg.2.1] with i h₁ h₂
    filter_upwards [h₁,h₂] with z hz hw
    exact hz.hasFDerivAt.add hw.hasFDerivAt

theorem linear (hf : JetRate l U x ε k a f) (hU : Tendsto U l atTop) (L : E →L[ℝ] F) :
    JetRate l U x ε k a (fun z => L (f z)) := by
  induction k generalizing E F a with
  | zero => exact hf.value.linear hU L
  | succ k ih =>
    refine construct (hf.1.linear hU L) ?_ (ih hf.2.2 (ContinuousLinearMap.compL ℝ X E F L))
    exact hf.2.1.mono fun _ hi => hi.mono fun z hz => L.hasFDerivAt.comp z hz.hasFDerivAt

theorem neg (hf : JetRate l U x ε k a f) (hU : Tendsto U l atTop) :
    JetRate l U x ε k a (fun z => -f z) :=
  hf.linear hU (-ContinuousLinearMap.id ℝ E)

theorem bilin (hf : JetRate l U x ε k a f) (hv : JetRate l U x ε k b v)
    (hU : Tendsto U l atTop) (L : E →L[ℝ] F →L[ℝ] H) :
    JetRate l U x ε k (a+b) (fun z => L (f z) (v z)) := by
  induction k generalizing E F H a b with
  | zero => exact (hf.value.linear hU L).apply hv.value
  | succ k ih =>
    have h₁ := ih (hf.lower.linear hU L) hv.2.2 (ContinuousLinearMap.compL ℝ X F H)
    have h₂ := ih (hv.lower.linear hU L.flip) hf.2.2 (ContinuousLinearMap.compL ℝ X E H)
    rw [← add_sub_assoc] at h₁
    rw [← add_sub_assoc,add_comm b] at h₂
    refine construct ((hf.1.linear hU L).apply hv.1) ?_ (h₁.add h₂ hU)
    filter_upwards [hf.2.1,hv.2.1] with i h₁ h₂
    filter_upwards [h₁,h₂] with z hz hw
    exact (L.hasFDerivAt.comp z hz.hasFDerivAt).clm_apply hw.hasFDerivAt

def grade (l : Filter ι) (U : ι → ℝ) (hU : Tendsto U l atTop) (x : ι → X) (ε : ℝ) (k : ℕ) :
    Grade (X → ℂ) where
  holds a f := JetRate l U x ε k a f
  weaken := weaken
  zero _ := zero
  one := const hU 1
  add h₁ h₂ := add h₁ h₂ hU
  neg h := neg h hU
  mul h₁ h₂ := bilin h₁ h₂ hU (ContinuousLinearMap.mul ℝ ℂ)

end JetRate
end Hilbert16.Flags
