module

public import Hilbert16.Insertion.ProgramSteps

@[expose] public section

/-! Joint induction with actual formulas returned by lower calls. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex
open Elimination Box
variable {K : GraphRules} (W : K.WidthRules) (V : Feedback K)
  {X : Vertex K} {F : X.box.Scalar} {L : HitFloor}
include W V

theorem modes (hf : F ∈ K.algebra X.chart) (hb : X.box.BoundedValues F) : X.Ends F L := by
  suffices H : ∀ (n : ℕ) (D : Vertex K), D.box.dim ≤ n → ∀ G, G ∈ K.algebra D.chart →
      D.box.BoundedValues G → ∀ δ, D.Ends G δ from H X.box.dim X le_rfl F hf hb L
  intro n
  induction n using Nat.strong_induction_on with
  | h n lower =>
    have H : ∀ (m : ℕ) (D : Vertex K), D.box.dim ≤ n → ∀ (G : D.box.Scalar) (g : D.box.Y → ℝ)
        (A : D.box.Axis), G ∈ K.algebra D.chart → D.box.Limits G g → A.Order g m → ∀ δ, D.Ends G δ := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m smaller =>
        intro D hD G g A hn hl ho δ
        by_cases hz : g D.box.b = 0
        swap
        · exact ends_stable (stable_of_limit hl.values hz)
        have hpos := ho.positive hl hz
        by_cases hu : m = 1
        · subst m
          exact regular W hn hl ho hz
        obtain ⟨S⟩ := D.has_centre G A m hn (ho.contacts hl (by omega))
        obtain ⟨σ,hs,hp⟩ := S.site.position δ
        let T := S.sub σ hs
        apply Ends.of_sub (σ := σ) (hs := hs)
        refine V.positioned (S := T) hp ?_ ?_
        · have ht : T.lower.box.dim < n := by
            change A.rest.dim < n
            have := A.dim
            omega
          exact lower _ ht T.lower le_rfl _ T.mass (bounded_of_limit T.C.mass_limit)
        intro R
        obtain ⟨u,k,hk,he,hk'⟩ := R.data.smaller
        exact smaller k hk R.Y (R.range.dim.trans hD) _ u R.E R.normal he hk' _
    intro D hD G he hb δ
    rcases K.order D.graph D.good he with hi | ⟨⟨U⟩⟩
    · exact ends_identical he hi
    obtain ⟨σ,hs,hq⟩ := δ.classify (D.chart.values (D.chart.W.monomial U.order))
    let E := D.sub σ hs
    let R : E.chart.W.First G := Language.reindex (B := D.chart) U σ hs
    let J := E.chart.W.normalize R.order G
    have hn : J ∈ K.algebra E.chart :=
      (((GraphRules.Signed.intro D.graph D.good he).normalize U.order).sub σ hs).mem
    have ht : E.box.Limits J R.coeff :=
      (GraphRules.Signed.intro E.graph E.good hn).differentiated.limits R.analytic R.limit
    apply Ends.of_sub (σ := σ) (hs := hs)
    refine ends_first (X := E) R (U.nonneg hb) hn hq ?_
    by_cases hz : R.coeff E.box.b = 0
    · obtain ⟨A,m,ho⟩ := ht.direction_of_zero R.nonzero hz
      exact H m E hD J _ _ hn ht ho _
    exact ends_stable (stable_of_limit ht.values hz)

theorem transverse {A : X.box.Axis} {m : ℕ} (S : X.Centre F A m)
    (ht : Axis.Transverse S.C) : Nonempty S.Scale := by
  obtain ⟨T⟩ := (modes W V (X := S.lower) S.mass (bounded_of_limit S.C.mass_limit)).1 ht.visible
  obtain ⟨I⟩ := S.image ⟨_,ht.visible⟩ T
  exact V.bounded S I ⟨_,ht.visible⟩ (I.lift.boundedLift ht)

end Hilbert16.Insertion.Vertex
