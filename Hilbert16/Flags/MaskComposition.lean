module

public import Hilbert16.Flags.MaskSize
public import Hilbert16.Flags.TwinLocations

@[expose] public section

/-! Uniform estimates for fixed formulas evaluated on one
test family. The next representative is evaluated at the
original image when passing through a substitution. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit

variable {ι X Y E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {U : ι → ℝ} (hu : Tendsto U l atTop) {a : ℝ} {n k : ℕ}
    {x : ι → X} {g : ι → Y → E} {f : ι → X → Y}

open Reexpansion (read derivative Near Agrees)
open Implicit.Indexed (Budget)
variable {D : Budget l} {q : ι → X → Y}

variable (M : Masks l)
open Reexpansion (compose)

namespace Masks.Pair
variable {M} {r : ι → Y → E}

theorem exp (h : M.Pair n x f q) : ExpJets l M.V n f x := (M.pair_iff.mp h).1

theorem frozen (h : M.Pair n x f q) : ExpJets l M.V n q x := by
  obtain ⟨_,_,h⟩ := h
  exact M.exp_iff.mpr h.frozen

theorem refl (h : ExpJets l M.V n f x) : M.Pair n x f f :=
  ⟨1,zero_lt_one,Twin.refl (M.exp_iff.mp h)⟩

theorem linear (h : M.Pair n x f q) (L : Y →L[ℝ] E) :
    M.Pair n x (fun i => L ∘ f i) (fun i => L ∘ q i) := by
  obtain ⟨a,ha,h⟩ := h
  exact ⟨a,ha,h.linear L⟩

theorem deriv (h : M.Pair (n+1) x f q) : M.Pair n x (derivative f) (derivative q) := by
  obtain ⟨a,ha,h⟩ := h
  exact ⟨a,ha,h.deriv⟩

theorem add {b c : ι → X → Y} (h : M.Pair n x f q) (ht : M.Pair n x b c) :
    M.Pair n x (f+b) (q+c) := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨d,hd,ht⟩ := ht
  exact ⟨min a d,lt_min ha hd,(h.allocation (min_le_left a d)).add (ht.allocation (min_le_right a d))⟩

theorem cong {b c : ι → X → Y} (h : M.Pair n x f q) (hb : Agrees l x f b) (hc : Agrees l x q c) :
    M.Pair n x b c := by
  obtain ⟨a,ha,h⟩ := h
  exact ⟨a,ha,h.congr (M.fst.eventually hb) (M.fst.eventually hc)⟩

theorem prod {b c : ι → X → E} (h : M.Pair n x f q) (ht : M.Pair n x b c) :
    M.Pair n x (fun i y => (f i y,b i y)) (fun i y => (q i y,c i y)) := by
  have hh := (h.linear (ContinuousLinearMap.inl ℝ Y E)).add (ht.linear (ContinuousLinearMap.inr ℝ Y E))
  exact hh.cong (.of_forall fun _ => .of_forall fun _ => by simp) (.of_forall fun _ => .of_forall fun _ => by simp)

theorem comp (hg : M.Pair n (read f x) g r) (hf : M.Pair n x f q) (he : read q x =ᶠ[l] read f x) :
    M.Pair n x (compose g f) (compose r q) := by
  obtain ⟨a,ha,hg⟩ := hg
  obtain ⟨d,hd,hf⟩ := hf
  exact ⟨min a d,lt_min ha hd,(hg.allocation (min_le_left a d)).follower (x := x ∘ Prod.fst) (f := f ∘ Prod.fst)
    (hf.allocation (min_le_right a d)) (M.fst.eventually he)⟩

end Masks.Pair


end Hilbert16.Flags.Response
