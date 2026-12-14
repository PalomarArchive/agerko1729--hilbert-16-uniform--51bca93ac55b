module

public import Hilbert16.Reexpansion.PendingStep

@[expose] public section

/-!
# Real reference induction for a negligible decision tree

The map, power and possible terminal factor are fixed
without knowing which continuous width function will be
used. No smallness estimate on ordinary slices is assumed.
-/

noncomputable section
open Filter Function Topology
namespace Hilbert16.Reexpansion.External
open Elimination Box
variable {P : Language} {B : Chart} {F : B.Scalar} {L : HitFloor}

/-- Properties of the terminal factor that can be carried
through the construction without additional classifications. -/
structure Terminals (P : Language) (Z : (D : Box) → HitFloor → D.Scalar → Prop) : Prop where
  zero : ∀ D L, Z D L 0
  small : ∀ (B : Chart) (F : B.Scalar) (H : B.W.First F) (L : HitFloor),
    P.normal B (B.W.normalize H.order F) → L.Negligible (B.values (B.W.monomial H.order)) →
      Z B.box L (B.W.monomial H.order)
  raised : ∀ {B : Box} {A : B.Axis} {L : HitFloor} (T : Plan A.rest L) {K}
    (C : Coordinate A.rest.ranges K A.t) (j : ℕ) (h : L.Negligible (fun i => K (A.rest.atHit i,A.z i)))
    (t : T.D.Scalar), Z T.D T.H t → Z (T.raised C j h) T.H (t ∘ T.projection)

theorem pending_with {Z : (D : Box) → HitFloor → D.Scalar → Prop} (z : Terminals P Z)
    (h : P.Skeleton B F L) (ha : Spreads B.box F) (k : ℕ) :
    ∃ T : Pending B.box F L k, Z T.D T.H T.test := by
  induction h generalizing k with
  | sub σ hs _ ih =>
    obtain ⟨T,hT⟩ := ih (ha.sub hs) k
    exact ⟨Pending.extend (Change.subseq _ σ hs) T,hT⟩
  | identity he => exact ⟨Pending.identity k he ha,z.zero _ _⟩
  | small H hd hm => exact ⟨Pending.small H hm k,z.small _ _ H _ hd hm⟩
  | @divide B F L H ho _ _ ih =>
    have ht := ih (ha.normalize _ H.order) k
    rcases ho.eq_or_lt with he | hp
    · rwa [← he,Scales.normalize_zero] at ht
    obtain ⟨T,hT⟩ := ht
    exact ⟨T.factor (Eventually.of_forall fun q => (mul_div_cancel₀ _ (B.W.pos _ _).ne').symm)
      ((B.W.small hp B.box.b).comp (B.box.slice_limit B.box.b)),hT⟩
  | simple _ _ C hh => exact ⟨Pending.simple C hh k,z.zero _ _⟩
  | @coarse B F L A m S _ hw _ _ ih =>
    obtain ⟨T,hT⟩ := ih (spreads (analytic_mass S.C)) (k*(2*m.factorial)+1)
    exact ⟨Pending.coarse S.C k hw T,z.raised T.toPlan S.C.chart (k+1) hw _ hT⟩
  | @rescale B F L A m S _ T _ _ ih =>
    obtain ⟨V,hV⟩ := ih (spreads T.expanded.analytic) k
    have hz := (slice_small T.monomial T.small).pow m
    exact ⟨Pending.extend T.range.change
      (V.factor (M := T.R.width^m) (Box.Axis.Calibrated.factor T.monomial).symm hz),hV⟩

theorem pending (h : P.Skeleton B F L) (ha : Spreads B.box F) (k : ℕ) :
    Nonempty (Pending B.box F L k) := by
  have ht : Terminals P (fun _ _ _ => True) := by constructor <;> intros <;> trivial
  obtain ⟨T,_⟩ := pending_with ht h ha k
  exact ⟨T⟩

/-- For the lower negligible call, analyticity of the
transverse coefficient mass is automatic. -/
theorem pending_centre {A : B.box.Axis} {m : ℕ} {S : Site B F A m} {hw : L.Visible S.w}
    (h : P.Skeleton S.lower S.C.H (S.floor hw)) (k : ℕ) : Nonempty (Pending A.rest S.C.H (S.floor hw) k) :=
  pending h (spreads (analytic_mass S.C)) k

end Hilbert16.Reexpansion.External
