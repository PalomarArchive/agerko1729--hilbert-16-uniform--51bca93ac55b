module

public import Hilbert16.Reexpansion.Newton
public import Hilbert16.Elimination.Stages

@[expose] public section

/-!
# Fixed analytic formulas and corrected anchors (§8.89)

The reference maps can vary even with the anchor. The
forward map and the width can vary only with the depth.
Correcting all sufficiently accurate trials produces actual
calibrated lifts with these same fixed formulas.
-/

noncomputable section
open Metric Filter Function Set Topology
namespace Hilbert16.Reexpansion
open Elimination Box Box.Axis

variable {B D : Box} {F : B.Scalar} {A : B.Axis} {m : ℕ} {C : A.Contacts F m}

structure Family (C : A.Contacts F m) (D : Box) where
  σ : ℕ → ℕ
  inc : StrictMono σ
  J : ((B.X × A.E) × ℝ) ≃L[ℝ] (D.X × D.Y)
  model : ℕ × ℕ → D.X × D.Y → D.X × D.Y
  forward : ℕ → D.X × D.Y → (B.X × A.E) × ℝ
  width : ℕ → D.Scalar
  floor : HitFloor
  order : ℕ

namespace Family
variable (T : Family C D)

abbrev L := lifts T.floor
abbrev init (_T : Family C D) := fun p : ℕ × ℕ => D.atHit p.2
abbrev target := fun p : ℕ × ℕ => T.J (A.rest.atHit (T.σ p.2),A.w F m (T.σ p.2))
abbrev trial := fun p : ℕ × ℕ => T.J ∘ T.forward p.1
abbrev localSet := balls T.L T.init T.order

structure Bounds : Prop where
  model : Reference T.L T.init T.order T.model
  trial : Trial T.L T.init T.order T.model T.trial
  error : T.L.Negligible (fun p => T.target p - T.trial p (T.init p))
  unit : ∀ᶠ q in over (depths atTop) T.localSet, T.width q.1.1 q.2 ≠ 0

def Matches (n : ℕ) (q : ℕ × ℕ → D.X × D.Y) (H : Correction D) (R : Calibrated C H.box) : Prop :=
  H.q = (fun i => q (n,i)) ∧ R.σ = T.σ ∧ R.forward = T.forward n ∧ R.width = T.width n

variable {T}

theorem Bounds.correct (h : T.Bounds) : ∃ q : ℕ × ℕ → D.X × D.Y,
    T.L.Negligible (fun p => q p - T.init p) ∧
    ∀ᶠ n in atTop, ∃ (H : Correction D) (R : Calibrated C H.box), T.Matches n q H R := by
  obtain ⟨N,hN,hn⟩ := h.model.radius
  have hb := hn T.trial h.trial
  have he := cost_bound h.model.loss h.error
  obtain ⟨q,hq,hs⟩ := solve hb he
  have hr : Tendsto (fun i => T.floor.r i ^ N) atTop (𝓝 0) := by
    simpa only [zero_pow (by omega : N ≠ 0)] using T.floor.zero.pow N
  refine ⟨q,hq,?_⟩
  filter_upwards [(at_depth _).mp hb,(at_depth _).mp (negligible_half he N),
    (at_depth _).mp hs,(at_depth _).mp (over_iff.mp h.unit),fixed_zero hq] with n hb he hs hu hz
  let M : Approximate C D := {
    σ := T.σ
    inc := T.inc
    J := T.J
    forward := T.forward n
    width := T.width n
    radius := fun i => T.floor.r i ^ N
    inverse := fun i => inv T.model T.init (n,i)
    small := hr
    ball := hb
    defect := he
    unit := by
      filter_upwards [T.floor.valid,hu] with i hi hu
      intro z hz
      exact hu z (closedBall_subset_closedBall (pow_le_pow_of_le_one hi.1.le hi.2 hN.le)
        (ball_subset_closedBall hz)) }
  let H : Correction D := ⟨fun i => q (n,i), by
    simpa only [init,norm_zero,← dist_eq_norm,dist_comm] using hz.norm⟩
  have hc : M.Calibrates H := hs.mono fun i hi => ⟨hi.1,T.J.injective hi.2.1,hi.2.2⟩
  exact ⟨H,M.lift hc,rfl,rfl,rfl,rfl⟩

end Family
end Hilbert16.Reexpansion
