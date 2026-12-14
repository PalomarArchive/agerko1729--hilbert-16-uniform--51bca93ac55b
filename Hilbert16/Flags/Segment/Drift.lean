module

public import Hilbert16.Flags.Segment.Covers
public import Hilbert16.Flags.Zone.Swept

@[expose] public section

/-! Alter the ordinary input up to high order in the imaginary
height, without changing the derivative along the real ray. -/

noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Response TrialSegment Implicit Gaussian Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {k : Filter γ}
  {f : Frame α} {n d : ℕ} {B A p C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β → Gaussian.Request ι d} {i j : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {P : L.TargetFamily m B (Y:=ι → ℂ)}

variable {U : L.TargetFamily m B (Y:=ι → ℂ)} {K : Set (ι→ℂ)}
  [l.NeBot] (h : P.Shift U d) (S : P.Attains bg K)
include h S

theorem Shift.margin_close (hw : ∀ᶠ x in m,|(P.place x).im| * P.speed i x ≤ 2) :
    Tendsto (fun x => U.margin i x - P.margin i x) m (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (h.cost S hw)
  filter_upwards [h.speed i,((S.forward_bounds hw).grows i).eventually_ge_atTop 0] with x hs hx
  change ‖U.speed i x*Real.cos (U.path i x).im-P.speed i x*Real.cos (P.path i x).im‖ ≤ _
  rw [hs,← mul_sub,norm_mul,Real.norm_of_nonneg hx,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((Real.abs_cos_sub_cos_le _ _).trans (Complex.abs_im_le_norm (U.path i x - P.path i x))) hx

theorem Shift.cuff_cover {ε : ℝ} (he : 0 < ε)
    (hw : ∀ᶠ x in m,P.place x ∈ L.goodCollar (P.anchor x) (P.background x) i ε) :
    ∀ᶠ x in m,U.place x ∈ L.goodCollar (U.anchor x) (U.background x) i (4/5*ε) ∨
      U.place x ∈ L.goodCollar (U.anchor x) (U.background x) i (5/4*ε) := by
  have hw' : ∀ᶠ x in m,|(P.place x).im| * P.speed i x ≤ 2 := hw.mono fun _ h => h.1
  have hh := (h.margin_close S hw').abs
  rw [abs_zero] at hh
  have hp : 0 < ε/20 := by positivity
  filter_upwards [hw,h.speed i,(h.cost S hw').eventually_le_const hp,hh.eventually_le_const hp,
    ((S.forward_bounds hw').grows i).eventually_gt_atTop 0] with x hx hs hu hh hv
  have hm : 2/3*ε ≤ P.margin i x := hx.2.2.1
  have hb : |(U.place x).im| * U.speed i x ≤ 2 := by rw [hs,h.place];exact hx.1
  have hh' : |U.margin i x - P.margin i x| ≤ |P.margin i x|/10 := by
    linarith [le_abs_self (P.margin i x)]
  have ha : |(U.path i x).im| ≤ Real.pi/2 :=
    (phase_survives hv (t:=0) le_rfl hx.2.1 (show 0+ε/20 ≤ P.margin i x by linarith) hu).1
  rcases split_cuff he hm hx.2.2.2 hh' with hl|hr
  · exact .inl ⟨hb,ha,hl⟩
  exact .inr ⟨hb,ha,hr⟩

theorem Shift.joints (i : Fin (n+1)) : P.joint i ≤ U.joint i := by
  intro s hs
  apply eventually_bind.mpr
  have hh := eventually_bind.mp hs
  filter_upwards [self_mem_nhdsWithin,(scale_width (by norm_num : (0:ℝ)<4/5)).eventually hh,
    (scale_width (by norm_num : (0:ℝ)<5/4)).eventually hh] with ε he h₁ h₂
  have ht : Tendsto id (P.cuff i ε) m := tendsto_id.mono_left inf_le_left
  have hw := (h.reindex ht).cuff_cover (S.reindex ht) he (i:=i)
    (eventually_inf_principal.mpr (.of_forall fun _ h => h))
  filter_upwards [hw,ht.eventually (eventually_inf_principal.mp h₁),ht.eventually (eventually_inf_principal.mp h₂)]
    with x hx h₁ h₂ using hx.elim h₁ h₂

end Hilbert16.Flags.Layout.TargetFamily
