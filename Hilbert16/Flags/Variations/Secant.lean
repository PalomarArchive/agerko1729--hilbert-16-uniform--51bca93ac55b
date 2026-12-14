module

public import Hilbert16.Flags.TaylorTrack
public import Hilbert16.Flags.SecantGrade

@[expose] public section

/-! Two integrations of the derivative estimate give a secant with a
fixed allowed loss on the first three values along the segment. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.TrialSegment
open Spectrum Implicit
variable {κ : Type} {l : Filter κ} {Z : κ → ℂ} {s : κ → ℂ} {a b c : ℝ}
    {f g j : κ → ℝ → ℂ}
local notation "U" => Complex.re ∘ Z

structure Step (l : Filter κ) (Z s : κ → ℂ) (f g : κ → ℝ → ℂ) : Prop where
  smooth : ∀ᶠ x in zone l,DifferentiableAt ℝ (f x.1) x.2
  defect : ∀ a,StripRate l (Complex.re ∘ Z) a (fun i t => deriv (f i) t - s i*g i t)

variable (h : Step l Z s f g) (hz : Tendsto (Complex.re ∘ Z) l atTop) (hs : Rate l (Complex.re ∘ Z) a s)

include h hz hs in
theorem Step.move (hg : StripRate l (U) b g) :
    StripRate l (U) (a+b) (fun i t => f i t - f i 0) := by
  have hh : StripRate l (U) (a+b) (fun i => deriv (f i)) :=
    ((h.defect (a+b)).add (hg.mul_left hs) (hz.comp tendsto_fst)).congr
      (.of_forall fun _ => sub_add_cancel _ _)
  exact hh.primitive (h.smooth.mono fun x hx => hx.hasDerivAt.sub_const _) (.of_forall fun _ => sub_self _)

include h hz hs in
theorem Step.error (k : Step l Z s g j) (hj : StripRate l (U) b j) :
    Rate l (U) (2*a+b) (fun i => f i 1 - f i 0 - s i*g i 0) := by
  have hg := (k.move hz hs hj).mul_left hs
  rw [show a+(a+b) = 2*a+b by ring] at hg
  let e := fun i (t : ℝ) => f i t - f i 0 - t • (s i*g i 0)
  have hh : StripRate l (U) (2*a+b) (fun i t => deriv (f i) t - s i*g i 0) := by
    apply ((h.defect (2*a+b)).add hg (hz.comp tendsto_fst)).congr
    exact .of_forall fun _ => by dsimp only [uncurry];ring
  have he : StripRate l (U) (2*a+b) e := by
    refine hh.primitive ?_ (.of_forall fun _ => by simp [e])
    filter_upwards [h.smooth] with x hx
    have hv := (hasDerivAt_id x.2).smul_const (s x.1*g x.1 0)
    rw [one_smul] at hv
    exact (hx.hasDerivAt.sub_const _).sub hv
  simpa only [e,one_smul] using he.endpoint (show (1:ℝ) ∈ Icc 0 1 by simp)

include h hz hs in
theorem Step.secant (k : Step l Z s g j)
    (hf : StripRate l (U) b f) (hg : StripRate l (U) b g) (hj : StripRate l (U) b j) :
    (valueGrade hz).Secant a b s (fun i => f i 0) (fun i => g i 0) (fun i => f i 1) :=
  ⟨hf.endpoint (t:=0) (by simp),hg.endpoint (t:=0) (by simp),h.error hz hs k hj⟩

include h hz hs in
theorem Step.pivot (k : Step l Z s g j) (hb : b ≤ 0)
    (hg : Rate l (U) 0 (fun i => g i 0)) (hj : StripRate l (U) b j) :
    (valueGrade hz).Secant (a+b) 0 s 0 (fun i => g i 0) (fun i => f i 1 - f i 0) := by
  refine ⟨Rate.zero (.of_forall fun _ => rfl),hg,?_⟩
  rw [sub_zero]
  exact (h.error hz hs k hj).weaken (show 2*(a+b)+0 ≤ 2*a+b by linarith)

end Hilbert16.Flags.TrialSegment





