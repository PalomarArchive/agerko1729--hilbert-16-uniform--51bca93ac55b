module

public import Hilbert16.Reexpansion.Squeezing
public import Hilbert16.Reexpansion.ZeroSlices

@[expose] public section

/-! The role of exterior monomials in the reference tolerance. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Reexpansion.External
open Elimination Box

variable {B : Chart} {F : B.Scalar} {a : Flags.Exponent B.n} {L : HitFloor}

theorem slice_small (hm : B.Monomial F) (hz : Tendsto (B.values F) atTop (𝓝 0)) :
    Tendsto (F ∘ B.box.slice) B.box.slices (𝓝 0) := by
  obtain ⟨a,c,hc,h⟩ := hm
  have ht : Tendsto (B.values (B.W.normalize a F)) atTop (𝓝 c) :=
    h.comp (tendsto_id.prodMk B.box.hy)
  have hp : 0 < a := by
    rcases lt_trichotomy a 0 with hn | rfl | hp
    · have he := hz.mul (tendsto_inv_atTop_zero.comp ((B.W.large hn B.box.b).comp B.box.hits))
      rw [zero_mul] at he
      have he' : Tendsto (B.values (B.W.normalize a F)) atTop (𝓝 0) := by
        simpa only [Chart.values,Scales.normalize,comp_def,Pi.mul_apply,Pi.inv_apply,div_eq_mul_inv] using he
      exact (hc (tendsto_nhds_unique ht he')).elim
    · rw [Scales.normalize_zero] at ht
      exact (hc (tendsto_nhds_unique ht hz)).elim
    exact hp
  have he := ((B.W.small hp B.box.b).comp (B.box.slice_limit B.box.b)).mul h
  rw [zero_mul] at he
  exact he.congr' (Eventually.of_forall fun _ => mul_div_cancel₀ _ (B.W.pos _ _).ne')

theorem Squeeze.divide (h : Squeeze B.box (B.W.normalize a F) L) (ha : 0 ≤ a) :
    Squeeze B.box F L := by
  rcases ha.eq_or_lt with he | hp
  · rwa [← he,Scales.normalize_zero] at h
  apply h.factor (M := B.W.monomial a) _ ((B.W.small hp _).comp (B.box.slice_limit _))
  exact Eventually.of_forall fun _ => (mul_div_cancel₀ _ (B.W.pos _ _).ne').symm

theorem Squeeze.small (H : B.W.First F)
    (h : (sliced B.box L).Negligible (B.W.monomial H.order ∘ B.box.slice)) :
    Squeeze B.box F L := by
  intro k
  have ht := H.limit.self_of_nhds.comp (B.box.slice_limit B.box.b)
  have he := (h.div ((sliced B.box L).visible_r.pow k)).zero.mul ht
  rw [zero_mul] at he
  refine ⟨external B.box L,Change.same _,he.congr' (Eventually.of_forall fun t => ?_)⟩
  change B.W.monomial H.order (B.box.slice t) / L.r t.1^k *
    (F (B.box.slice t) / B.W.monomial H.order (B.box.slice t)) = F (B.box.slice t) / L.r t.1^k
  rw [div_mul_eq_mul_div,mul_div_cancel₀ _ (B.W.pos _ _).ne']

variable {P : Language} {A : B.box.Axis} {m : ℕ} {S : Site B F A m}

theorem Squeeze.rescale (T : P.Rescaling S) (h : Squeeze T.D.box T.R.field (T.next L)) :
    Squeeze B.box F L := by
  apply Squeeze.carry T.range.change
  have hz := (slice_small T.monomial T.small).pow m
  exact h.factor (M := T.R.width^m) ((Box.Axis.Calibrated.factor T.monomial).symm) hz

end Hilbert16.Reexpansion.External
