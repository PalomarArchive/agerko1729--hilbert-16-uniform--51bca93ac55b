module

public import Hilbert16.Insertion.Rebuild

@[expose] public section

/-! Differential re-expansion on the calling chart, for any filter
of trial points and any width bounding the pivot on it. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags
variable {B : Box} {A : B.Axis} {F : B.Scalar} {m : ℕ} (C : A.Contacts F m)
open Reexpansion

theorem Core.freeze {f : B.Scalar} (h : Core B.ranges (pivot C)) (hf : Core B.ranges f) :
    Core B.ranges (f ∘ Insertion.freeze C) := by
  have he := Core.realize C h hf
  let X := (B.X × A.E) × ℝ
  let P : X →L[ℝ] X := (ContinuousLinearMap.fst ℝ _ _).prod 0
  let t := A.rest.ranges ×ˢ 𝓝 (0:ℝ)
  have hp : Tendsto P t t := tendsto_fst.prodMk tendsto_const_nhds
  obtain ⟨L,g,hg,hL⟩ := change_formula C h
  have ht := (he.pre P hp).along L hg (hL ▸ change_goes C)
  rw [← hL] at ht
  exact ht

variable {ι : Type*} {l : Filter ι} (D : Floor l) {f : B.Scalar} (hk : Core B.ranges (pivot C))
  (hf : Core B.ranges f)
include hk hf

theorem rebuild_error {x : ι → B.X × B.Y} (hx : Tendsto x l B.ranges)
    {M : ℝ} (hw : ∀ᶠ i in l, |pivot C (x i)| ≤ M * D.r i) (n k : ℕ) :
    JetRate l (clock D) x 0 k ((n:ℝ)-k) (f ∘ freeze C - rebuild C f n) := by
  let S := reverse (f ∘ realize C)
  have ht := (Core.realize C hk hf).reverse_estimate D ((change_goes C).comp hx) hw k n
  obtain ⟨L,g,hg,hL⟩ := change_formula C hk
  rw [hL] at ht
  have he := rate_translate L (time D) (hg.rate hx (time D)) ht
  rw [← hL] at he
  refine he.congr ?_
  filter_upwards [hx.eventually (eventually_bind.mp (rebuild_near C hk hf n))] with i hi
  filter_upwards [hi] with z hz
  exact congrArg₂ (· - ·) (congrFun (freeze_eq C f) z) hz

theorem rebuild_jets {x : ℕ → ι → B.X × B.Y}
    (hx : ∀ᶠ n in atTop, Tendsto (x n) l B.ranges)
    (hw : ∀ᶠ n in atTop, ∃ M : ℝ, ∀ᶠ i in l, |pivot C (x n i)| ≤ M * D.r i) (k : ℕ) :
    Reexpansion.Jets (lifts D) (points x) (points x) k (fun _ => f ∘ freeze C) (family (rebuild C f)) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)-k) atTop atTop :=
    by simpa only [sub_eq_add_neg] using tendsto_natCast_atTop_atTop.atTop_add
        (tendsto_const_nhds (x := -(k:ℝ)))
  refine compare D (f := fun _ => f ∘ freeze C) (a := 0) ht ?_ ?_
  · exact hx.mono fun _ h => (Core.freeze C hk hf).rate h (time D)
  filter_upwards [hx,hw] with n hn hd
  obtain ⟨M,hM⟩ := hd
  exact rebuild_error C D hk hf hn hM n k

end Hilbert16.Insertion
