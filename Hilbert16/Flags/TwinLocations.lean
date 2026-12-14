module

public import Hilbert16.Flags.TwinOperations

@[expose] public section

/-! Closure for common base points on a tail of the filter. -/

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
variable {y x' y' : ι → X} {r : ι → Y → E}

theorem indexed_shift (h : Indexed.Jets D x y n f q) (hx : x =ᶠ[l] x') (hy : y =ᶠ[l] y') :
    Indexed.Jets D x' y' n f q := by
  induction n generalizing Y with
  | zero => exact h.value.congr (hx.mono fun i he => congrArg (f i) he) (hy.mono fun i he => congrArg (q i) he)
  | succ n ih =>
    refine ⟨h.value.congr (hx.mono fun i he => congrArg (f i) he) (hy.mono fun i he => congrArg (q i) he),
      (h.2.1.and hx).mono fun i hi => ?_,(h.2.2.1.and hy).mono fun i hi => ?_,ih h.2.2.2⟩
    · rw [← hi.2]; exact hi.1
    · rw [← hi.2]; exact hi.1

theorem Twin.follower (hg : Twin D n (read f x) g r) (hf : Twin D n x f q)
    (he : read q x =ᶠ[l] read f x) : Twin D n x (compose g f) (compose r q) := by
  refine Twin.of_jets ?_ ?_ ((indexed_shift hg.jets .rfl he.symm).comp hf.jets)
  · filter_upwards [hg.live.smooth,hf.live.smooth] with i hi hk
    exact hi.comp (x i) hk
  filter_upwards [hg.frozen.smooth,hf.frozen.smooth,he] with i hi hk ht
  rw [← ht] at hi
  exact hi.comp (x i) hk

theorem Twin.allocation {b : ℝ} (h : Twin D n x f q) (hb : b ≤ D.a) :
    Twin {D with a := b} n x f q :=
  ⟨h.live,h.frozen,h.gap.smooth,fun k hk => (h.gap.bound k hk).weaken hb⟩

theorem Twin.linear (h : Twin D n x f q) (L : Y →L[ℝ] E) : Twin D n x (fun i => L ∘ f i) (fun i => L ∘ q i) :=
  Twin.of_jets (h.live.linear D.large L).smooth (h.frozen.linear D.large L).smooth (h.jets.linear L)

theorem Twin.add {b c : ι → X → Y} (h : Twin D n x f q) (ht : Twin D n x b c) : Twin D n x (f+b) (q+c) :=
  Twin.of_jets (h.live.add D.large ht.live).smooth (h.frozen.add D.large ht.frozen).smooth (h.jets.add ht.jets)

theorem Twin.congr {b c : ι → X → Y} (h : Twin D n x f q)
    (hb : Agrees l x f b) (hc : Agrees l x q c) : Twin D n x b c :=
  ⟨h.live.congr hb,h.frozen.congr hc,h.gap.congr ((hb.and hc).mono fun _ he => he.1.sub he.2)⟩

theorem Twin.refl (h : Orders l D.U 0 n x f) : Twin D n x f f := by
  refine ⟨h,h,?_⟩
  rw [sub_self]
  exact Orders.const (.zero (.of_forall fun _ => rfl))


end Hilbert16.Flags.Response
