module

public import Hilbert16.Elimination.Site

@[expose] public section

/-!
# The unbounded transverse ratio (§8.89, step 6a)

If no bounded lift is possible along any subsequence, the
inverse ratio tends to zero. This gives visibility of the
original equation already at the uncorrected hits.
-/

noncomputable section
open Set Filter Function Topology
namespace Hilbert16.Elimination.Box.Axis.CentreImage

variable {B D : Box} {F : B.Scalar} {A : B.Axis} {m : ℕ} {C : A.Contacts F m}
  (R : CentreImage C D) {L : HitFloor}

def widths := R.width ∘ D.atHit
def heights := A.w F m ∘ R.σ

theorem unit_ratio : Tendsto (fun i => C.H (A.rest.atHit (R.σ i)) / R.widths i^(2*m.factorial))
    atTop (𝓝 R.limit) := by
  apply (R.converges.comp D.hits).congr'
  filter_upwards [R.hit] with i hi
  exact (R.identity _).symm.trans (congrArg (fun p => C.H p / R.widths i^(2*m.factorial)) hi)

theorem width_visible (h : L.Visible (C.H ∘ A.rest.atHit)) :
    (L.pull R.inc.tendsto_atTop).Visible R.widths := by
  have h₁ := h.pull R.inc.tendsto_atTop
  have h₂ := Floor.moderate_of_limit (D := L.pull R.inc.tendsto_atTop) R.unit_ratio
  have he : (L.pull R.inc.tendsto_atTop).Visible (fun i => R.widths i^(2*m.factorial)) :=
    h₁.factor h₂ (Eventually.of_forall fun i => (div_mul_cancel₀ _ (pow_ne_zero _ (R.width_pos _).ne')).symm)
  exact he.of_pow (by positivity) (R.small.comp D.hits)

def Escapes := Tendsto (fun i => |R.ratio i|) atTop atTop

theorem alternatives : Nonempty R.BoundedLift ∨ R.Escapes := by
  by_cases h : ∃ M : ℝ, ∃ᶠ i in atTop, |R.ratio i| ≤ M
  · obtain ⟨M,h⟩ := h
    have he : ∃ᶠ i in atTop, R.ratio i ∈ Icc (-M) M := h.mono fun _ hi => abs_le.mp hi
    obtain ⟨v,_,φ,hφ,hv⟩ := isCompact_Icc.tendsto_subseq' he
    exact Or.inl ⟨⟨φ,hφ,v,hv⟩⟩
  right
  apply tendsto_atTop.mpr
  intro M
  have hh := not_frequently.mp (not_exists.mp h M)
  exact hh.mono fun _ hi => (lt_of_not_ge hi).le

variable {R}

theorem Escapes.relative (h : R.Escapes) :
    Tendsto (fun i => R.widths i / R.heights i) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.norm_eq_abs,← abs_inv,inv_div,comp_def,ratio,widths,heights] using
    tendsto_inv_atTop_zero.comp h

theorem Escapes.height_visible (h : R.Escapes) (hh : L.Visible (C.H ∘ A.rest.atHit)) :
    (L.pull R.inc.tendsto_atTop).Visible R.heights := by
  refine (R.width_visible hh).of_le ?_
  filter_upwards [h.eventually_ge_atTop 1] with i hi
  have hp := R.width_pos (D.atHit i)
  change |R.width (D.atHit i)| ≤ |A.w F m (R.σ i)|
  rwa [ratio,abs_div,le_div_iff₀ (abs_pos.mpr hp.ne'),one_mul] at hi

theorem Escapes.field_visible (h : R.Escapes) (hh : L.Visible (C.H ∘ A.rest.atHit)) :
    (L.pull R.inc.tendsto_atTop).Visible (F ∘ B.atHit ∘ R.σ) := by
  let T := C.along (A.rest.hits.comp R.inc.tendsto_atTop) (A.z_limit.comp R.inc.tendsto_atTop)
  have hm := T.narrow (s := R.widths) (r := R.heights)
    (Eventually.of_forall fun _ => (R.width_pos _).ne')
    (R.unit_ratio.norm.eventually (eventually_le_nhds (lt_add_one _))) h.relative
  apply (T.visible_of_dominant (h.height_visible hh) hm).congr
  exact Eventually.of_forall fun i => congrArg F (Prod.ext rfl (A.read_coords _))

end Hilbert16.Elimination.Box.Axis.CentreImage
