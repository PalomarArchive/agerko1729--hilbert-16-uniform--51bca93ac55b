module

public import Hilbert16.Flags.TaylorSlope
public import Hilbert16.Dbar

@[expose] public section

/-! Real differentiation along the chord between two roots
preserves flat errors in the Cauchy–Riemann equations. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.TrialSegment
open Implicit
variable {ι : Type} {l : Filter ι} {U : ι → ℝ} (hu : Tendsto U l atTop) {a b : ℝ}
  {d : ι → ℂ} {f g : ι → ℝ → ℂ}

open Complex CauchyGreen
variable {c : ι → ℂ} {H : ℕ → ι → ℂ → ℂ}

def chord (c d : ι → ℂ) (i : ι) (t : ℝ) : ℂ := c i + t • d i

def rows (c d : ι → ℂ) (H : ℕ → ι → ℂ → ℂ) (k : ℕ) (i : ι) (t : ℝ) :=
  H k i (chord c d i t)

theorem direction_eq (F : ℂ → ℂ) (z w : ℂ) :
    fderiv ℝ F z w = w * fderiv ℝ F z 1 + (star w - w) * dbar F z := by
  have he : w = w.re • (1:ℂ) + w.im • I := by simp [real_smul,re_add_im]
  nth_rw 1 [he]
  rw [map_add,map_smul,map_smul]
  unfold dbar
  apply Complex.ext <;> simp [real_smul,mul_re,mul_im] <;> ring

theorem rows_deriv (k : ℕ) (i : ι) (t : ℝ)
    (h : DifferentiableAt ℝ (H k i) (chord c d i t)) :
    HasDerivAt (rows c d H k i) (fderiv ℝ (H k i) (chord c d i t) (d i)) t := by
  have ht := ((hasDerivAt_id' t).smul_const (d i)).const_add (c i)
  rw [one_smul] at ht
  exact h.hasFDerivAt.comp_hasDerivAt _ ht

structure Directional (l : Filter ι) (U : ι → ℝ) (c d : ι → ℂ)
    (H : ℕ → ι → ℂ → ℂ) : Prop where
  diff : ∀ k, ∀ᶠ q in zone l, DifferentiableAt ℝ (H k q.1) (chord c d q.1 q.2)
  bound : ∀ k, StripRate l U 0 (rows c d H k)
  jac : ∀ k r, StripRate l U r (fun i t =>
    fderiv ℝ (H k i) (chord c d i t) 1 - rows c d H (k+1) i t)
  bar : ∀ k r, StripRate l U r (fun i t => dbar (H k i) (chord c d i t))

include hu in
theorem Directional.track (h : Directional l U c d H) (hd : Rate l U 0 d) :
    TaylorTrack l U d (rows c d H) := by
  have hs : Rate l U 0 (fun i => star (d i)) := hd.of_le (.of_forall fun _ => by simp)
  have hr : Rate l U 0 (fun i => star (d i) - d i) := by
    simpa only [sub_eq_add_neg] using hs.add hd.neg hu
  refine ⟨fun k => (h.diff k).mono fun q hq => (rows_deriv k q.1 q.2 hq).differentiableAt,
    h.bound, fun k r => ?_⟩
  have he := ((h.jac k r).mul_left hd).add ((h.bar k r).mul_left hr) (hu.comp tendsto_fst)
  rw [zero_add] at he
  refine he.congr ?_
  filter_upwards [h.diff k] with q hq
  dsimp only [uncurry]
  rw [(rows_deriv k q.1 q.2 hq).deriv,direction_eq (H k q.1) _ (d q.1)]
  ring


end Hilbert16.Flags.TrialSegment
