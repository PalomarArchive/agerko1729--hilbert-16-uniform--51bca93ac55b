module

public import Hilbert16.Elimination.Lift

@[expose] public section

/-!
# Exact elimination for isolated zeros (§§8.89, 8.93)

There are two classes of scalar fields. The first admits leading
normalization and the second admits regular coordinate changes.
The width and comparison for a visible centre are inputs. The
directional multiplicity drop and termination are conclusions.
-/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination
open Box

/-- After taking a subsequence, the scalar is locally identical
to zero or has a leading normalization with a nonzero germ. -/
def Normalizes (N : (D : Box) → D.Scalar → Prop) (B : Box) (F : B.Scalar) : Prop :=
  ∃ (σ : ℕ → ℕ) (hs : StrictMono σ),
    let D := B.sub σ hs
    D.Identical F ∨ ∃ (G : D.Scalar) (g : D.Y → ℝ),
      N D G ∧ D.SameZeros F G ∧ D.Limits G g ∧ ¬ g =ᶠ[𝓝 D.b] 0

/-- A single calibrated rescaling. Auxiliary graphs are solved
before the ordinary dimension is counted. -/
def Rescales (N : (D : Box) → D.Scalar → Prop) {B : Box} {F : B.Scalar}
    {A : B.Axis} {m : ℕ} (C : A.Contacts F m) : Prop :=
  ∃ (D : Box) (E : D.Axis) (G : D.Scalar) (g : D.Y → ℝ), D.dim ≤ B.dim ∧ N D G ∧
    Nonempty (D.Lift G F B.atHit) ∧ D.Limits G g ∧ Nonempty (Axis.Comparison C E G g)

/-- Sufficient closure conditions for the *exact* mode. Establishing
the last implication from the visible and negligible modes and the
re-expansion and calibration results is a separate problem. -/
structure Calculus where
  eligible : (D : Box) → D.Scalar → Prop
  normalized : (D : Box) → D.Scalar → Prop
  first : ∀ B F, eligible B F → Normalizes normalized B F
  operations : ∀ B F, normalized B F → ∀ (g : B.Y → ℝ) (A : B.Axis) (m : ℕ),
    B.Limits F g → A.Order g m → 2 ≤ m → Nonempty (A.Contacts F m) →
    ∃ C : A.Contacts F m,
      (∀ (σ : ℕ → ℕ) (hs : StrictMono σ), (∀ i, A.w F m (σ i) = 0) →
        eligible (A.rest.sub σ hs) (Axis.restrict C)) ∧
      (Axis.Transverse C → Rescales normalized C)

namespace Calculus
variable (K : Calculus)

/-- The outer induction decreases the ordinary dimension. The inner
induction may revisit the same dimension, but only with a smaller
directional order. -/
theorem exact (B : Box) (F : B.Scalar) (h : K.eligible B F) : ¬ B.Isolated F := by
  suffices H : ∀ n (B : Box), B.dim ≤ n → ∀ F, K.eligible B F → ¬ B.Isolated F from
    H B.dim B le_rfl F h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have H : ∀ (m : ℕ) (D : Box), D.dim ≤ n → ∀ (G : D.Scalar) (g : D.Y → ℝ) (A : D.Axis),
        K.normalized D G → D.Limits G g → A.Order g m → ¬ D.Isolated G := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih' =>
        intro D hd G g A hn hl ho hi
        have hm := ho.two_le hl hi
        obtain ⟨C,hc,hv⟩ := K.operations D G hn g A m hl ho hm (ho.contacts hl hm)
        rcases Axis.alternatives C hi with ⟨σ,hs,hw,hbad⟩ | ht
        · have hdim : A.rest.dim < n := by have := A.dim; omega
          exact ih _ hdim (A.rest.sub σ hs) le_rfl _ (hc σ hs hw) hbad
        obtain ⟨D',E,G',g',hd',hn',⟨L⟩,hl',⟨cmp⟩⟩ := hv ht
        obtain ⟨k,hk,ho'⟩ := cmp.drop
        exact ih' k hk D' (hd'.trans hd) G' g' E hn' hl' ho' (L.isolated hi)
    intro D hd G he hi
    obtain ⟨σ,hs,h⟩ := K.first D G he
    have hz := hi.sub hs
    rcases h with he | ⟨G',g',hn,hsame,hl,hg⟩
    · exact he.not_isolated hz
    have hi' := hz.transfer hsame
    obtain ⟨A,m,ho⟩ := hl.direction hg hi'
    exact H m (D.sub σ hs) hd G' g' A hn hl ho hi'

end Calculus
end Hilbert16.Elimination
