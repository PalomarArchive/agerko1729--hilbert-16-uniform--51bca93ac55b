module

public import Hilbert16.Elimination.Stages

@[expose] public section

/-! Promotion of a regular ordinary coordinate (§8.89, step 3). -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination
open Box
variable {B : Box} {F : B.Scalar} {g : B.Y → ℝ} {A : B.Axis} {m : ℕ}

theorem Box.Axis.Order.positive (h : A.Order g m) (hl : B.Limits F g) (hz : g B.b = 0) : 0 < m := by
  apply Nat.pos_of_ne_zero
  rintro rfl
  apply (h.data hl).1
  rw [jet,iteratedDeriv_zero,Axis.profile,show (A.b,A.t) = A.coords B.b from rfl,A.read_coords]
  exact hz

abbrev Box.Axis.Simple (A : B.Axis) (F : B.Scalar) := Coordinate A.rest.ranges (A.field F) A.t

theorem Box.Axis.Order.simple (h : A.Order g 1) (hl : B.Limits F g) : Nonempty (A.Simple F) := by
  obtain ⟨ht,hz⟩ := h.data hl
  simpa only [Nat.sub_self,vertical_zero] using
    contact one_pos ht (A.analytic_field hl) (A.vertical_limit hl 1) (hz 0 one_pos)

namespace Language
variable (P : Language) {Q : Chart} {G : Q.Scalar} {U : Q.box.Axis}

/-- Here the new coordinate *is* the equation. Its signed
positive width is a monomial times a regular unit. -/
structure SimpleLift (C : U.Simple G) where
  D : Chart
  R : Q.box.Change D.box
  valid : P.records.Valid Q D R G
  input : D.box.X × D.box.Y → (Q.box.X × U.E) × ℝ
  large : Tendsto (input ∘ D.box.slice) D.box.slices (U.rest.ranges ×ˢ 𝓝 0)
  restores : ∀ᶠ q in D.box.slices, R.map (D.box.slice q) = U.put (C.restore (input (D.box.slice q)))
  monomial : D.Monomial (Prod.snd ∘ input)

theorem SimpleLift.returns {P : Language} {C : U.Simple G} (T : P.SimpleLift C) :
    P.records.Returns Q G := by
  refine ⟨T.D,T.R,T.valid,T.monomial.congr ?_⟩
  filter_upwards [T.restores,T.large.eventually C.large] with q he hq
  change _ = G (T.R.map (T.D.box.slice q))
  rw [he]
  exact (C.apply_restore hq).symm

end Language
end Hilbert16.Elimination
