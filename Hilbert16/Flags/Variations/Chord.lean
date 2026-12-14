module

public import Hilbert16.Flags.Variations.Secant
public import Hilbert16.Flags.Variations.GradientLimit
public import Hilbert16.Flags.DirectionalTracks

@[expose] public section

/-! Restrict uniform estimates on complex scalar arguments to
a straight real segment. Its displacement may itself be complex. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.TrialSegment
open Implicit
variable {κ X : Type} {l : Filter κ} {m : Filter (κ × ℂ)} {Z c s : κ → ℂ}
  {γ : κ → ℂ → X} {F G : X → ℂ} {a b : ℝ}
local notation "U" => Complex.re ∘ Z

def insertChord (c s : κ → ℂ) (x : κ × ℝ) := (x.1,chord c s x.1 x.2)

def pathChord (γ : κ → ℂ → X) (c s : κ → ℂ) (i : κ) := γ i ∘ chord c s i

theorem chord_discs {r : κ → ℝ} (h : ∀ᶠ i in l,‖c i‖ ≤ r i ∧ ‖c i+s i‖ ≤ r i) :
    Tendsto (insertChord c s) (zone l) (discs l r) := by
  intro S hS
  apply eventually_prod_principal_iff.mpr
  filter_upwards [h,discs.every.mp hS] with i hi hs t ht
  apply hs
  have he : chord c s i t = (1-t) • c i + t • (c i+s i) := by
    unfold chord;module
  rw [he]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ht.2),Real.norm_of_nonneg ht.1]
  linarith [mul_le_mul_of_nonneg_left hi.1 (sub_nonneg.mpr ht.2),mul_le_mul_of_nonneg_left hi.2 ht.1]

structure DiscStep (m : Filter (κ × ℂ)) (Z : κ → ℂ) (γ : κ → ℂ → X) (F G : X → ℂ) : Prop where
  smooth : ∀ᶠ x in m,DifferentiableAt ℝ (F ∘ γ x.1) x.2
  defect : ∀ d ∈ ({1,Complex.I} : Set ℂ),∀ a,Rate m (Complex.re ∘ Z ∘ Prod.fst) a
    (fun x => fderiv ℝ (F ∘ γ x.1) x.2 d - d*G (uncurry γ x))

variable (ht : Tendsto (insertChord c s) (zone l) m)
include ht

theorem chord_bound (h : Rate m ((U) ∘ Prod.fst) b (F ∘ uncurry γ)) :
    StripRate l (U) b (fun x => F ∘ pathChord γ c s x) := fun t hv => ht.eventually (h t hv)

theorem DiscStep.step (h : DiscStep m Z γ F G) (hz : Tendsto (U) l atTop) (hs : Rate l (U) b s) :
    Step l Z s (fun x => F ∘ pathChord γ c s x) (fun x => G ∘ pathChord γ c s x) := by
  let A := fun x : κ × ℝ => fderiv ℝ (F ∘ γ x.1) (chord c s x.1 x.2)
  let g := G ∘ uncurry (pathChord γ c s)
  have hd : ∀ᶠ x in zone l,HasDerivAt (F ∘ pathChord γ c s x.1) (A x (s x.1)) x.2 := by
    filter_upwards [ht.eventually h.smooth] with x hx
    have he := ((hasDerivAt_id' x.2).smul_const (s x.1)).const_add (c x.1)
    rw [one_smul] at he
    change DifferentiableAt ℝ (F ∘ γ x.1) (chord c s x.1 x.2) at hx
    exact hx.hasFDerivAt.comp_hasDerivAt x.2 he
  refine ⟨hd.mono fun _ h => h.differentiableAt,fun a => ?_⟩
  have hr (d) (hm : d ∈ ({1,Complex.I} : Set ℂ)) (u : ℂ → ℝ) (hu : ∀ z,|u z| ≤ ‖z‖) :
      Rate (zone l) ((U) ∘ Prod.fst) a (fun x => u (s x.1) • (A x d - d*g x)) := by
    have he : Rate (zone l) ((U) ∘ Prod.fst) (a-b) (fun x => A x d - d*g x) :=
      fun t hv => ht.eventually (h.defect d hm (a-b) t hv)
    have hb : Rate (zone l) ((U) ∘ Prod.fst) b (s ∘ Prod.fst) :=
      fun t hv => tendsto_fst.eventually (hs t hv)
    rw [← show b+(a-b) = a by ring]
    exact hb.product he (.of_forall fun _ => by rw [norm_smul,Real.norm_eq_abs];gcongr;apply hu)
  apply ((hr 1 (by simp) _ Complex.abs_re_le_norm).add
    (hr Complex.I (by simp) _ Complex.abs_im_le_norm) (hz.comp tendsto_fst)).congr
  filter_upwards [hd] with x hx
  change _ = deriv (F ∘ pathChord γ c s x.1) x.2 - s x.1*g x
  rw [hx.deriv]
  let z := s x.1
  have he : z = z.re • (1:ℂ) + z.im • Complex.I := by simp [Complex.real_smul,Complex.re_add_im]
  change _ = A x z - z*g x
  conv_rhs => rw [he,map_add,map_smul,map_smul]
  simp only [Complex.real_smul,z]
  ring

end Hilbert16.Flags.TrialSegment



