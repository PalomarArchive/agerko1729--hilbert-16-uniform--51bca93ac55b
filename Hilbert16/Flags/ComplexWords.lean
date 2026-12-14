module

public import Hilbert16.Flags.TaylorProjection
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Wirtinger Taylor coefficients on the segment of unknowns

The monomial is an independent function of the parameters. The
unknown moves along the segment, with derivatives computed by
real calculus. The two copies of the coordinate set distinguish
ordinary and conjugate derivatives.
-/

noncomputable section
open Filter Function Set Topology
namespace Hilbert16.Flags.TrialSegment
open Implicit
variable {I : Type*} [Fintype I] [DecidableEq I]

def component (v : I → ℂ) : I ⊕ I → ℂ
  | .inl i => v i
  | .inr i => starRingEnd ℂ (v i)

def wirtinger (F : (I → ℂ) →L[ℝ] ℂ) : I ⊕ I → ℂ
  | .inl i => (F (Pi.single i 1) - Complex.I * F (Pi.single i Complex.I)) / 2
  | .inr i => (F (Pi.single i 1) + Complex.I * F (Pi.single i Complex.I)) / 2

omit [Fintype I] in
theorem wirtinger_single (F : (I → ℂ) →L[ℝ] ℂ) (i : I) (z : ℂ) :
    F (Pi.single i z) =
      wirtinger F (.inl i) * z + wirtinger F (.inr i) * starRingEnd ℂ z := by
  have he : z = z.re • (1:ℂ) + z.im • Complex.I := by
    simpa only [Complex.real_smul,mul_one] using (Complex.re_add_im z).symm
  conv_lhs => rw [he,Pi.single_add,Pi.single_smul,Pi.single_smul,map_add,map_smul,map_smul]
  simp only [Complex.real_smul,wirtinger]
  have h₁ := Complex.add_conj z
  have h₂ := Complex.sub_conj z
  push_cast at h₁ h₂
  linear_combination - (F (Pi.single i 1)) / 2 * h₁ +
    Complex.I * (F (Pi.single i Complex.I)) / 2 * h₂ +
    (z.im : ℂ) * (F (Pi.single i Complex.I)) * Complex.I_mul_I

theorem wirtinger_apply (F : (I → ℂ) →L[ℝ] ℂ) (v : I → ℂ) :
    F v = ∑ j : I ⊕ I, wirtinger F j * component v j := by
  rw [Fintype.sum_sum_type,← Finset.sum_add_distrib]
  conv_lhs => rw [← Finset.univ_sum_single v,map_sum]
  exact Finset.sum_congr rfl fun i _ => wirtinger_single F i (v i)

variable {ι : Type*} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {l : Filter ι} {U : ι → ℝ} {x : ι → X} {k N : ℕ} {b : ℝ}

def partialWord (f : X → (I → ℂ) → ℂ) : List (I ⊕ I) → X → (I → ℂ) → ℂ
  | [] => f
  | j :: w => fun z v => wirtinger (fderiv ℝ (partialWord f w z) v) j

def segment (c d : X → I → ℂ) (p : ℝ × X) : I → ℂ := c p.2 + p.1 • d p.2
def along (f : X → (I → ℂ) → ℂ) (c d : X → I → ℂ) (w : List (I ⊕ I)) (p : ℝ × X) :=
  partialWord f w p.2 (segment c d p)
def signed (d : X → I → ℂ) (j : I ⊕ I) (z : X) := component (d z) j

variable {f : X → (I → ℂ) → ℂ} {c d : X → I → ℂ}

theorem along_derivative (w : List (I ⊕ I)) (p : ℝ × X)
    (h : DifferentiableAt ℝ (partialWord f w p.2) (segment c d p))
    (hg : DifferentiableAt ℝ (along f c d w) p) :
    dt (along f c d w) p =
      (∑ j, along f c d (j :: w) * constantAlong (signed d j)) p := by
  have hd : HasDerivAt (fun t => segment c d (t,p.2)) (d p.2) p.1 := by
    have hh := ((hasDerivAt_id p.1).smul_const (d p.2)).const_add (c p.2)
    rw [one_smul] at hh
    exact hh
  have HH := h.hasFDerivAt.comp_hasDerivAt p.1 hd
  rw [(hasDerivAt hg).unique HH,wirtinger_apply,Finset.sum_apply]
  rfl

omit [Fintype I] [DecidableEq I] in
theorem signed_small (hU : Tendsto U l atTop)
    (h : ∀ i, JetRate l U x 0 k b (fun z => d z i)) (j : I ⊕ I) :
    JetRate l U x 0 k b (signed d j) := by
  cases j with
  | inl i => exact h i
  | inr i => exact (h i).linear hU Complex.conjCLE.toContinuousLinearMap

omit [Fintype I] [DecidableEq I] in
theorem signed_smooth (h : ∀ i, ∀ᶠ p in l, ContDiffAt ℝ k (fun z => d z i) (x p))
    (j : I ⊕ I) : Smooth l x k (constantAlong (signed d j)) := by
  have he : ∀ᶠ p in l, ContDiffAt ℝ k (signed d j) (x p) := by
    cases j with
    | inl i => exact h i
    | inr i => exact (h i).mono fun p hp => Complex.conjCLE.contDiff.contDiffAt.comp _ hp
  filter_upwards [tendsto_fst.eventually he] with p hp
  exact hp.comp (sample x p) contDiffAt_snd

/-- The independent derivatives on the trial tube that are used
in the finite Taylor comparison. -/
structure Trial (f : X → (I → ℂ) → ℂ) (c d : X → I → ℂ)
    (l : Filter ι) (U : ι → ℝ) (x : ι → X) (k N : ℕ) : Prop where
  smooth : ∀ w, w.length < N → Smooth l x (k+1) (along f c d w)
  diff : ∀ w, w.length < N → ∀ᶠ i in zone l, ∀ᶠ p in 𝓝 (sample x i),
    DifferentiableAt ℝ (partialWord f w p.2) (segment c d p)
  top : ∀ w, w.length = N → Bounds l U x k 0 (along f c d w)

theorem Trial.data (h : Trial f c d l U x k N) (hU : Tendsto U l atTop)
    (hs : ∀ i, ∀ᶠ p in l, ContDiffAt ℝ (↑(k+1)) (fun z => d z i) (x p))
    (hd : ∀ i, JetRate l U x 0 k b (fun z => d z i)) :
    Data (along f c d) (signed d) l U x k N b where
  smooth := h.smooth
  directions := signed_smooth hs
  derivative w hw := by
    filter_upwards [h.diff w hw,(h.smooth w hw).near] with i h₁ h₂
    filter_upwards [h₁,h₂] with p h₁ h₂
    exact along_derivative w p h₁ h₂
  last := h.top
  small := signed_small hU hd

end Hilbert16.Flags.TrialSegment
