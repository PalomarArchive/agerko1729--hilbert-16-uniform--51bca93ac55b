module

public import Hilbert16.Flags.IndexedEquation
public import Hilbert16.Flags.ResponseTwin

@[expose] public section

/-! Comparing a determination with its frozen germ after
substitution and after selection of a regular root. -/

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

open Reexpansion (compose)
variable {r : ι → Y → E}

theorem Twin.comp (hg : Twin D n (read f x) g r) (hf : Twin D n x f q)
    (he : read q x = read f x) : Twin D n x (compose g f) (compose r q) := by
  apply Twin.of_jets
  · filter_upwards [hg.live.smooth,hf.live.smooth] with i hi hk
    exact hi.comp (x i) hk
  · have h := hg.frozen.smooth
    rw [← he] at h
    filter_upwards [h,hf.frozen.smooth] with i hi hk
    exact hi.comp (x i) hk
  exact (show Indexed.Jets D (read f x) (read q x) n g r by rw [he]; exact hg.jets).comp hf.jets

theorem Twin.implicit [CompleteSpace Y] {K L : ι → X × Y → Y}
    (hs : Indexed.Solved D x K f) (ht : Indexed.Solved D x L q)
    (he : read q x = read f x) (h₀ : Rate l D.U 0 (read f x))
    (hf : ∀ᶠ i in l,ContDiffAt ℝ ↑(n+1) (f i) (x i))
    (hq : ∀ᶠ i in l,ContDiffAt ℝ ↑(n+1) (q i) (x i))
    (hK : Twin D (n+1) (read (Reexpansion.graph f) x) K L) :
    Twin D (n+1) x f q := by
  have hy : read (Reexpansion.graph q) x = read (Reexpansion.graph f) x :=
    funext fun i => congrArg (Prod.mk (x i)) (congrFun he i)
  apply Twin.of_jets hf hq (Indexed.Jets.implicit hs ht ?_ ?_)
  · rw [he]
    exact ⟨h₀,h₀,Rate.zero (.of_forall fun _ => sub_self _)⟩
  rw [hy]
  exact hK.deriv.jets


end Hilbert16.Flags.Response
