module

public import Hilbert16.Flags.Segment.Border
public import Hilbert16.Flags.Segment.Angle
public import Hilbert16.Flags.Segment.Shift

@[expose] public section

/-! Two fixed overlapping widths cover a collar after a small
relative angular displacement. -/

noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Response TrialSegment Implicit Gaussian Complexify Transfer
variable {α β γ ι : Type} {l : Filter α} {m : Filter β} {k : Filter γ}
  {f : Frame α} {n d : ℕ} {B A p C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β → Gaussian.Request ι d} {i j : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {P : L.TargetFamily m B (Y:=ι → ℂ)}

variable {q : Filter (β × ℂ)} {W : L.TargetFamily (comap (Prod.fst : β × ℂ → β) m) B (Y := ι → ℂ)}

lemma scale_width {c : ℝ} (hc : 0 < c) : Tendsto (fun t : ℝ => c*t) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have hh : Tendsto (fun t : ℝ => c*t) (𝓝[>] 0) (𝓝 (c*0)) := ((continuous_const.mul continuous_id).tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using hh
  exact eventually_mem_nhdsWithin.mono fun _ h => mul_pos hc h

lemma move_joint (hf : Tendsto Prod.fst q (P.joint i))
    (he : ∀ᶠ z in q,∀ ε > 0,P.place z.1 ∈ L.goodCollar (P.anchor z.1) (P.background z.1) i ε →
      W.place z ∈ L.goodCollar (W.anchor z) (W.background z) i (4/5*ε) ∨
      W.place z ∈ L.goodCollar (W.anchor z) (W.background z) i (5/4*ε)) : q ≤ W.joint i := by
  intro s hs
  have h : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ᶠ x in m,∀ z : β × ℂ,z.1 = x →
      W.place z ∈ L.goodCollar (W.anchor z) (W.background z) i ε → z ∈ s := by
    filter_upwards [eventually_bind.mp hs] with ε h
    exact eventually_comap.mp (eventually_inf_principal.mp h)
  have hh : ∀ᶠ x in P.joint i,∃ ε > 0,P.place x ∈ L.goodCollar (P.anchor x) (P.background x) i ε ∧
      ∀ z : β × ℂ,z.1 = x →
        (W.place z ∈ L.goodCollar (W.anchor z) (W.background z) i (4/5*ε) ∨
          W.place z ∈ L.goodCollar (W.anchor z) (W.background z) i (5/4*ε)) → z ∈ s := by
    apply eventually_bind.mpr
    filter_upwards [eventually_mem_nhdsWithin,(scale_width (by norm_num : (0:ℝ)<4/5)).eventually h,
      (scale_width (by norm_num : (0:ℝ)<5/4)).eventually h] with ε he h₁ h₂
    refine eventually_inf_principal.mpr ?_
    filter_upwards [h₁,h₂] with x h₁ h₂ hx
    exact ⟨ε,he,hx,fun z hz hg => hg.elim (h₁ z hz) (h₂ z hz)⟩
  filter_upwards [he,hf.eventually hh] with z he hh
  obtain ⟨ε,hε,hx,h⟩ := hh
  exact h z rfl (he ε hε hx)

lemma move_rim (hf : Tendsto Prod.fst q (P.rim i p))
    (he : ∀ A,∀ᶠ z in q,W.place z ∈ L.targetZone (W.anchor z) (W.background z) A B p i)
    (hg : ∀ᶠ z in q,|W.margin i z-P.margin i z.1| ≤ |P.margin i z.1|/10) : q ≤ W.rim i p := by
  refine le_inf (le_inf (map_le_iff_le_comap.mp (hf.mono_right (P.rim_le i p)))
    (le_iInf fun A => le_principal_iff.mpr (he A))) (map_le_iff_le_comap.mp ?_)
  have ht := (P.rim_margin i p).comp hf
  have hu : Tendsto (fun z => W.margin i z-P.margin i z.1) q (𝓝 0) :=
    squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using hg)
      (by simpa only [comp_apply,abs_zero,zero_div] using ht.abs.div_const 10)
  change Tendsto (W.margin i) q (𝓝 0)
  simpa only [comp_apply,sub_add_cancel,zero_add] using hu.add ht

end Hilbert16.Flags.Layout.TargetFamily
