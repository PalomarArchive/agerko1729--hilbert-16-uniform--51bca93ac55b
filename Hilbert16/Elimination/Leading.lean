module

public import Hilbert16.Elimination.Weights

@[expose] public section

/-!
# Signed leading terms on a saturated flag (§8.67)

Local pointwise boundedness with the free inputs of the hits
excludes negative leading order. The limiting germ is recovered
before making any uniform estimates of the derivatives.
-/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination
open Flags Box

def Box.Converges (B : Box) (F : B.Scalar) (g : B.Y → ℝ) : Prop :=
  ∀ᶠ y in 𝓝 B.b, Tendsto F (B.free ×ˢ 𝓝 y) (𝓝 (g y))

def Box.BoundedValues (B : Box) (F : B.Scalar) : Prop :=
  ∀ᶠ y in 𝓝 B.b, ∃ M : ℝ, ∀ᶠ i in atTop, ‖F (B.x i,y)‖ ≤ M

namespace Box
variable {B : Box} {F : B.Scalar} {g : B.Y → ℝ}

theorem Converges.targets (h : B.Converges F g) :
    ∀ᶠ y in 𝓝 B.b, Tendsto (fun i => F (B.x i,y)) atTop (𝓝 (g y)) :=
  h.mono fun _ hv => hv.comp (B.hx.prodMk tendsto_const_nhds)

theorem Converges.line (h : B.Converges F g) (A : B.Axis) :
    ∀ᶠ v in 𝓝 A.t, Tendsto (fun i => A.field F (A.rest.atHit i,v)) atTop (𝓝 (A.profile g v)) := by
  have hc : Continuous A.read := continuous_const.add A.e.continuous
  have hh : Tendsto (fun t => A.read (A.b,t)) (𝓝 A.t) (𝓝 B.b) := by
    rw [← A.read_coords B.b]
    exact (hc.tendsto _).comp (tendsto_const_nhds.prodMk_nhds tendsto_id)
  filter_upwards [hh.eventually h] with v hv
  have he : Tendsto (fun i => A.read (A.y i,v)) atTop (𝓝 (A.read (A.b,v))) :=
    (hc.tendsto _).comp (A.rest.hy.prodMk_nhds tendsto_const_nhds)
  exact hv.comp (B.hx.prodMk he)

end Box

namespace Scales
variable {B : Box} {n : ℕ} {D : Scales B n} {F : B.Scalar}

@[simp] theorem normalize_zero : D.normalize 0 F = F := by simp [normalize]

structure First (D : Scales B n) (F : B.Scalar) where
  order : Exponent n
  coeff : B.Y → ℝ
  analytic : AnalyticAt ℝ coeff B.b
  nonzero : ¬ coeff =ᶠ[𝓝 B.b] 0
  limit : B.Converges (D.normalize order F) coeff

theorem First.resolved (H : D.First F) : B.Resolved F :=
  Or.inr ⟨D.leading H.order F H.coeff H.analytic H.nonzero H.limit⟩

theorem First.nonneg (H : D.First F) (h : B.BoundedValues F) : 0 ≤ H.order := by
  by_contra! hn
  apply H.nonzero
  filter_upwards [h,H.limit.targets] with y hy ht
  have ha := (D.large hn y).comp (B.hx.prodMk tendsto_const_nhds)
  have hv := (tendsto_inv_atTop_zero.comp ha).zero_mul_isBoundedUnder_le hy
  have he : Tendsto (fun i => D.normalize H.order F (B.x i,y)) atTop (𝓝 0) := by
    simpa only [normalize,Pi.div_apply,div_eq_inv_mul,comp_apply] using hv
  exact tendsto_nhds_unique ht he

theorem First.small (H : D.First F) (h : 0 < H.order) : B.Small F := by
  filter_upwards [H.limit] with y hy
  have he := (D.small h y).mul hy
  rw [zero_mul] at he
  exact he.congr' (Eventually.of_forall fun q => mul_div_cancel₀ _ (D.pos _ _).ne')

/-- Either the real function is small on the box or it has a
leading pair with common ordinary coefficient. -/
def Asymptotic (D : Scales B n) (F : B.Scalar) : Prop := B.Small F ∨ Nonempty (D.First F)

theorem Asymptotic.resolved (h : D.Asymptotic F) : B.Resolved F := by
  rcases h with h | ⟨⟨H⟩⟩
  · exact Or.inl h
  exact H.resolved

theorem Asymptotic.bounded (h : D.Asymptotic F) (hb : B.BoundedValues F) :
    ∃ g, AnalyticAt ℝ g B.b ∧ B.Converges F g := by
  rcases h with h | ⟨⟨H⟩⟩
  · exact ⟨fun _ => 0,analyticAt_const,h⟩
  rcases (H.nonneg hb).eq_or_lt with he | hp
  · exact ⟨H.coeff,H.analytic,by simpa only [← he,normalize_zero] using H.limit⟩
  exact ⟨fun _ => 0,analyticAt_const,H.small hp⟩

end Scales
end Hilbert16.Elimination
