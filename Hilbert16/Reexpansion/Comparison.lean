module

public import Hilbert16.Reexpansion.Reverse
public import Hilbert16.Reexpansion.Implicit

@[expose] public section

/-!
# Fixed differential requests on a Taylor family

Each fixed order has a separate loss. The thresholds for
the anchor index can depend on that order and on the depth.
-/

noncomputable section
open Filter Function Set Topology
namespace Hilbert16.Reexpansion
open Elimination Flags TrialSegment
variable {ι : Type*} {l : Filter ι} (D : Floor l)
variable {X E Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {x : ℕ → ι → X} {a : ℝ} {k : ℕ} {e : ℕ → ℝ} {f g : ℕ → X → E}

abbrev points (x : ℕ → ι → X) (p : ℕ × ι) := x p.1 p.2
abbrev family (f : ℕ → X → E) (p : ℕ × ι) := f p.1

theorem bounded (h : ∀ᶠ n in atTop, JetRate l (clock D) (x n) 0 k a (f n)) :
    Jets (lifts D) (points x) (points x) k (family f) (family f) := by
  induction k generalizing E a with
  | zero => exact Compared.same (decreasing D h)
  | succ k ih =>
    have h₁ : Near (depths l) (points x) (family f) := (at_depth l).mpr (h.mono fun _ hn => hn.2.1)
    exact ⟨Compared.same (decreasing D (h.mono fun _ hn => hn.1)),h₁,h₁,
      ih (f := derivative f) (h.mono fun _ hn => hn.2.2)⟩

theorem error (he : Tendsto e atTop atTop)
    (h : ∀ᶠ n in atTop, JetRate l (clock D) (x n) 0 k (e n) (f n)) :
    Jets (lifts D) (points x) (points x) k (family f) (fun _ _ => 0) := by
  have hh {Y : Type} [NormedAddCommGroup Y] {v : ℕ × ι → Y}
      (hv : ∀ᶠ n in atTop, Implicit.Rate l (clock D) (e n) (fun i => v (n,i))) :
      Compared (lifts D) v (fun _ => 0) := by
    have ht := increasing D he hv
    exact ⟨ht.moderate,by simpa only [sub_zero] using ht⟩
  induction k generalizing E with
  | zero => exact hh h
  | succ k ih =>
    have h₁ : Near (depths l) (points x) (family f) := (at_depth l).mpr (h.mono fun _ hn => hn.2.1)
    have h₂ : ∀ᶠ n in atTop, JetRate l (clock D) (x n) 0 k (e n) (derivative f n) := by
      filter_upwards [h] with n hn
      simpa only [sub_zero] using hn.2.2
    exact Jets.construct (hh (h.mono fun _ hn => hn.1))
      (h₁.mono fun _ hi => hi.mono fun _ hz => hz.hasFDerivAt)
      (Eventually.of_forall fun _ => Eventually.of_forall fun z => hasFDerivAt_const 0 z) (ih h₂)

theorem compare (he : Tendsto e atTop atTop)
    (hb : ∀ᶠ n in atTop, JetRate l (clock D) (x n) 0 k a (f n))
    (h : ∀ᶠ n in atTop, JetRate l (clock D) (x n) 0 k (e n) (f n-g n)) :
    Jets (lifts D) (points x) (points x) k (family f) (family g) := by
  have hh := (bounded D hb).sub (error D (f := f-g) he h).symm
  simpa only [sub_zero,Pi.sub_apply,sub_sub_cancel,family] using hh

/-- This statement allows the sampled points to depend on
the depth. The rescaling exponent and all three rate losses
are chosen before the depth. -/
theorem Segment.reexpand [CompleteSpace E] [CompleteSpace Y] {S : Segment X E Y} {b c t : ℝ}
    (ha : 0 < a) (ht : 0 ≤ t)
    (hv : ∀ᶠ n in atTop, ∀ᶠ i in zone l, S.Valid (sample (x n) i))
    (hp : ∀ᶠ n in atTop, JetRate (zone l) (clock D ∘ Prod.fst) (sample (x n)) t k a (constantAlong S.pivot))
    (hf : ∀ᶠ n in atTop, Bounds l (clock D) (x n) k b (S.derivative n ∘ S.path))
    (hg : ∀ᶠ n in atTop, Bounds l (clock D) (x n) k c (S.tower 0)) :
    Jets (lifts D) (points x) (points x) k (fun _ => S.goal) (family S.approximation) := by
  have hh : Tendsto (fun n : ℕ => (n:ℝ)*a + b - k*t) atTop atTop := by
    simp only [sub_eq_add_neg,add_assoc]
    exact (tendsto_natCast_atTop_atTop.atTop_mul_const ha).atTop_add tendsto_const_nhds
  refine compare D (f := fun _ => S.goal) hh
    (hg.mono fun _ h => h.restrict (time D) ⟨zero_le_one,le_rfl⟩) ?_
  filter_upwards [hv,hp,hf] with n hv hp hf
  exact Segment.estimate hv (time D) hp ht hf

end Hilbert16.Reexpansion
