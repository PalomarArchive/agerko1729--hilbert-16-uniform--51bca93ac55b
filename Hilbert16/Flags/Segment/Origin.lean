module

public import Hilbert16.Flags.Segment.Drift
public import Hilbert16.Flags.TargetRecovery

@[expose] public section

/-! Use a master on the full zone of one level. The target
family agrees with the underlying moving paths there. -/

noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Moving
open TargetFamily Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β}
  {f : Frame α} {n d k : ℕ} {M B A p U C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β × ℂ → Gaussian.Request ι d} {i : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {drift : Option ℝ} {T : L.Moving m A B U p drift}
  {P X : L.TargetFamily (T.points 0 (T.zone i)) B (Y:=ι→ℂ)}
local notation "ℛ" => T.points 0 (T.zone i)

def Origin (T : L.Moving m A B U p drift) (i : Fin (n+1))
    (P : L.TargetFamily (T.points 0 (T.zone i)) B (Y:=ι→ℂ)) :=
    ∀ᶠ x in T.points 0 (T.zone i),P.anchor x = T.a x.1 ∧ P.background x = T.b x.1 ∧ P.place x = x.2

variable (h : T.Origin i P)
include h

omit [Fintype ι] in
lemma Origin.zone : ∀ᶠ x in ℛ,P.place x ∈ L.targetZone (P.anchor x) (P.background x) A B U i := by
  filter_upwards [h,T.here 0 (T.zone i),
    (T.val_large i 0 (T.zone i)).eventually_ge_atTop (max (2*U) (Real.exp 2)+1)] with x hx ht hv
  rw [hx.1,hx.2.1,hx.2.2]
  have hb := (T.D x.1).zone_sector i ht.1
  refine ⟨hb,?_⟩
  obtain ⟨t,hr,hy⟩ := ((T.D x.1).motion i).buffer _ ht.1
  let z := L.path (T.a x.1) (T.b x.1) i x.2
  have he : |z.re - T.val i x| ≤ 1 := ((T.D x.1).strip _ _ hb).real_error
  have hg : max (2*U) (Real.exp 2) ≤ z.re := by linarith [(abs_le.mp he).1]
  have hz := (Real.exp_pos _).trans_le ((le_max_right _ _).trans hg)
  have hn := (hg.trans (le_abs_self _)).trans (Complex.abs_re_le_norm z)
  have hu := (le_max_left _ _).trans hn
  have hl := (le_max_right _ _).trans hn
  have hs := correction_compare hz hb.2.2 hr.1 hr.2 hu
    ((Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hl)).mpr hl)
  have hp : 0 ≤ (correction U z).re :=
    le_trans (by positivity) (correction_lower hz hb.2.2 (hr.1.trans hr.2) hu)
  have hc : (correction U z).re ≤ (correction t z).re := by
    apply le_of_mul_le_mul_left _ (show 0 < 1+(U-t) by linarith [hr.2])
    exact (mul_le_mul_of_nonneg_right (by linarith [hr.2]) hp).trans hs
  exact hy.trans (sub_le_sub_left hc _)

omit [Fintype ι] in
lemma Origin.joint [m.NeBot] : T.narrow i 0 ≤ P.joint i := by
  intro s hs
  change ∀ᶠ ε in 𝓝[>] (0:ℝ),s ∈ T.points 0 (T.collar i ε)
  filter_upwards [TestPath.small_parameters one_pos,eventually_bind.mp hs] with ε he hs
  have ht := T.collar_zone i 0 he
  have hw := (eventually_inf_principal.mp hs).filter_mono ht
  filter_upwards [hw,h.filter_mono ht,T.here 0 (T.collar i ε)] with x hx hh ht
  apply hx
  rw [hh.1,hh.2.1,hh.2.2]
  exact ht.1

omit [Fintype ι] in
lemma Origin.flank : Tendsto (P.margin i) (T.flank i 0) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  refine ⟨ε,he,?_⟩
  filter_upwards [h,T.here 0 (T.zone i)] with x hx ht hu
  have hb := (T.D x.1).zone_sector i ht.1
  have hv : 0 ≤ (T.D x.1).margin i x.2 :=
    mul_nonneg ((T.D x.1).rate_pos _ hb.1).le (Real.cos_nonneg_of_mem_Icc (abs_le.mp hb.2.2))
  change dist (P.margin i x) 0 < ε
  rw [TargetFamily.margin,hx.1,hx.2.1,hx.2.2]
  change dist ((T.D x.1).margin i x.2) 0 < ε
  rwa [dist_zero_right,Real.norm_of_nonneg hv]

end Hilbert16.Flags.Layout.Moving
