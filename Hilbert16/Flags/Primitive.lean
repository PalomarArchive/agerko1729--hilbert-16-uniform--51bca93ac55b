module

public import Hilbert16.Flags.FrozenScale
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section

/-!
# Jet estimates along a trial segment

Mixed derivatives commute on the trial tube. The mean value
bound on the unit segment therefore passes a uniform rate
estimate to the primitive vanishing at its initial endpoint.
-/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.TrialSegment
open Implicit
variable {ι : Type*} {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def zone (l : Filter ι) : Filter (ι × ℝ) := l ×ˢ 𝓟 (Icc 0 1)
def sample (x : ι → X) (p : ι × ℝ) := (p.2,x p.1)

def first : ((ℝ × X) →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E (1,0)
def second : ((ℝ × X) →L[ℝ] E) →L[ℝ] (X →L[ℝ] E) :=
  (ContinuousLinearMap.compL ℝ X (ℝ × X) E).flip (ContinuousLinearMap.inr ℝ ℝ X)
def liftFirst : E →L[ℝ] ((ℝ × X) →L[ℝ] E) :=
  ContinuousLinearMap.smulRightL ℝ (ℝ × X) E (ContinuousLinearMap.fst ℝ ℝ X)
def liftSecond : (X →L[ℝ] E) →L[ℝ] ((ℝ × X) →L[ℝ] E) :=
  (ContinuousLinearMap.compL ℝ (ℝ × X) X E).flip (ContinuousLinearMap.snd ℝ ℝ X)

theorem split (A : (ℝ × X) →L[ℝ] E) : liftFirst (first A) + liftSecond (second A) = A := by
  apply ContinuousLinearMap.ext
  rintro ⟨t,v⟩
  change t • A (1,0) + A (0,v) = A (t,v)
  rw [← map_smul,← map_add]
  simp

def dt (f : ℝ × X → E) := first ∘ fderiv ℝ f
def dx (f : ℝ × X → E) := second ∘ fderiv ℝ f
def cut (t : ℝ) (f : ℝ × X → E) (z : X) := f (t,z)

variable {f g : ℝ × X → E} {y : ℝ × X}

theorem hasDerivAt (h : DifferentiableAt ℝ f y) :
    HasDerivAt (fun t => f (t,y.2)) (dt f y) y.1 :=
  (h.hasFDerivAt.comp y.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) y.1 y.2)).hasDerivAt

theorem hasFDerivAt (h : DifferentiableAt ℝ f y) :
    HasFDerivAt (cut y.1 f) (dx f y) y.2 :=
  h.hasFDerivAt.comp y.2 (hasFDerivAt_prodMk_right _ _)

theorem commute (h : ContDiffAt ℝ 2 f y) : dt (dx f) y = dx (dt f) y := by
  have h₁ : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have he := h.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])
  have h₂ := (second.hasFDerivAt.comp y h₁.hasFDerivAt).fderiv
  have h₃ := (first.hasFDerivAt.comp y h₁.hasFDerivAt).fderiv
  change first (fderiv ℝ (second ∘ fderiv ℝ f) y) =
    second (fderiv ℝ (first ∘ fderiv ℝ f) y)
  rw [h₂,h₃]
  exact ContinuousLinearMap.ext fun v => he (1,0) (0,v)

variable {x : ι → X} {l : Filter ι} {U : ι → ℝ} {k : ℕ} {a : ℝ} {t : ℝ}

theorem tendsto_section (ht : t ∈ Icc 0 1) : Tendsto (fun i => (i,t)) l (zone l) :=
  tendsto_id.prodMk (tendsto_principal.mpr (Eventually.of_forall fun _ => ht))

def Smooth (l : Filter ι) (x : ι → X) (k : ℕ) (f : ℝ × X → E) :=
  ∀ᶠ i in zone l, ContDiffAt ℝ (k:ℕ) f (sample x i)

def Bounds (l : Filter ι) (U : ι → ℝ) (x : ι → X) (k : ℕ) (a : ℝ) (f : ℝ × X → E) :=
  JetRate (zone l) (U ∘ Prod.fst) (sample x) 0 k a f

theorem Smooth.near (h : Smooth l x (k+1) f) : NearDiff (zone l) (sample x) f := by
  filter_upwards [h] with i hi
  exact (hi.eventually (by simp)).mono fun _ hz => hz.differentiableAt (by simp)

theorem Smooth.differentiate (h : Smooth l x (k+1) f) : Smooth l x k (dx f) := by
  filter_upwards [h] with i hi
  exact second.contDiff.contDiffAt.comp _ (hi.fderiv_right (m := k) (by simp))

theorem Smooth.commute (h : Smooth l x (k+1+1) f) :
    NearEq (zone l) (sample x) (dt (dx f)) (dx (dt f)) := by
  filter_upwards [h] with i hi
  filter_upwards [hi.eventually (by simp)] with z hz
  exact TrialSegment.commute (hz.of_le (by exact_mod_cast (show 2 ≤ k+1+1 by omega)))

theorem near_cut (ht : t ∈ Icc 0 1) (h : NearDiff (zone l) (sample x) f) :
    ∀ᶠ i in l, ∀ᶠ z in 𝓝 (x i), HasFDerivAt (cut t f) (cut t (dx f) z) z := by
  filter_upwards [(tendsto_section ht).eventually h] with i hi
  have ht' : Tendsto (fun z : X => (t,z)) (𝓝 (x i)) (𝓝 (sample x (i,t))) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact (ht'.eventually hi).mono fun z hz => hasFDerivAt hz

theorem Bounds.restrict (h : Bounds l U x k a f) (hU : Tendsto U l atTop) (ht : t ∈ Icc 0 1) :
    JetRate l U x 0 k a (cut t f) := by
  have hv {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {b : ℝ} {f : ℝ × X → Y}
      (h : Rate (zone l) (U ∘ Prod.fst) b (f ∘ sample x)) : Rate l U b (cut t f ∘ x) :=
    fun d hd => (tendsto_section ht).eventually (h d hd)
  induction k generalizing E a with
  | zero => exact hv h
  | succ k ih =>
    exact JetRate.construct (hv h.1) (near_cut ht h.2.1)
      (ih (h.2.2.linear (hU.comp tendsto_fst) second))

theorem value_primitive (hf : NearDiff (zone l) (sample x) f)
    (h₀ : NearEq l x (cut 0 f) 0)
    (h : Rate (zone l) (U ∘ Prod.fst) a (dt f ∘ sample x)) :
    Rate (zone l) (U ∘ Prod.fst) a (f ∘ sample x) := by
  intro d hd
  apply eventually_prod_principal_iff.mpr
  filter_upwards [eventually_prod_principal_iff.mp hf,h₀,eventually_prod_principal_iff.mp (h d hd)]
    with i hi h₀ hb
  intro t ht
  have he : f (0,x i) = 0 := h₀.eq_of_nhds
  have hm := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun s => f (s,x i))
    (f' := fun s => dt f (s,x i)) (C := Real.exp (-d*U i))
    (fun s hs => (hasDerivAt ((hi s hs).self_of_nhds)).hasDerivWithinAt)
    (fun s hs => hb s (Ico_subset_Icc_self hs)) t ht
  rw [he,sub_zero,sub_zero] at hm
  exact hm.trans (mul_le_of_le_one_right (Real.exp_nonneg _) ht.2)

theorem primitive (hU : Tendsto U l atTop) (hf : Smooth l x (k+1) f)
    (h₀ : NearEq l x (cut 0 f) 0) (h : Bounds l U x k a (dt f)) :
    Bounds l U x k a f := by
  have hu : Tendsto (U ∘ Prod.fst) (zone l) atTop := hU.comp tendsto_fst
  induction k generalizing E with
  | zero => exact value_primitive hf.near h₀ h
  | succ k ih =>
    have hz : NearEq l x (cut 0 (dx f)) 0 := by
      filter_upwards [near_cut ⟨le_rfl,zero_le_one⟩ hf.near,h₀.deriv] with i hi he
      filter_upwards [hi,he] with z hz h
      simpa [hz.fderiv] using h
    have hd : Bounds l U x k a (dt (dx f)) := by
      have H := h.2.2.linear hu second
      rw [sub_zero] at H
      exact H.congr hf.commute.symm
    have hx := ih hf.differentiate hz hd
    have hh := ((JetRate.lower h).linear hu liftFirst).add (JetRate.linear hx hu liftSecond) hu
    refine ⟨value_primitive hf.near h₀ h.1,hf.near,?_⟩
    rw [sub_zero]
    exact hh.congr (Eventually.of_forall fun _ => Eventually.of_forall fun z => split (fderiv ℝ f z))

end Hilbert16.Flags.TrialSegment
