module

public import Hilbert16.Elimination.Steps

@[expose] public section

/-!
# Joint induction on ordinary dimension and directional order

Conditional versions of the visible conclusion (§8.89) and
the structural part of the negligible conclusion (§8.77).
The elementary construction hypotheses are listed in
`Language.Constructions`. In particular no general
realization theorem for negligible trees is assumed proved.
-/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination.Language
open Box
variable {P : Language} {B : Chart} {F : B.Scalar} {L : HitFloor}

namespace Constructions
variable (K : P.Constructions)
include K

theorem modes (h : P.eligible B F) : P.Ends B F L := by
  suffices H : ∀ (n : ℕ) (D : Chart), D.box.dim ≤ n → ∀ G, P.eligible D G →
      ∀ δ, P.Ends D G δ from H B.box.dim B le_rfl F h L
  intro n
  induction n using Nat.strong_induction_on with
  | h n lower =>
    have H : ∀ (m : ℕ) (D : Chart), D.box.dim ≤ n → ∀ (G : D.Scalar) (g : D.box.Y → ℝ)
        (A : D.box.Axis), P.normal D G → D.box.Limits G g → A.Order g m → ∀ δ, P.Ends D G δ := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m smaller =>
        intro D hD G g A hn hl ho δ
        by_cases hz : g D.box.b = 0
        swap
        · exact ends_of_stable (stable_of_limit hl.values hz)
        have hpos := ho.positive hl hz
        by_cases hu : m = 1
        · subst m
          exact K.regular hn hl ho (hz ▸ hl.values.comp D.box.hits)
        obtain ⟨S,hS⟩ := K.site D G hn A m (ho.contacts hl (by omega))
        obtain ⟨σ,hs,hp⟩ := S.position δ
        let T := S.sub σ hs
        have hT := K.site_sub S hS σ hs
        apply Ends.of_sub (σ := σ) (hs := hs)
        refine K.positioned hT hp ?_ ?_
        · have ht : T.lower.box.dim < n := by
            change A.rest.dim < n
            have := A.dim
            omega
          exact lower _ ht T.lower le_rfl _ (K.mass _ hT)
        intro R
        obtain ⟨u,k,hk,he,hk'⟩ := R.smaller
        exact smaller k hk R.D (R.range.dim.trans hD) _ u R.E R.normal he hk' _
    intro D hD G he δ
    rcases K.first _ _ he with hi | ⟨U,ha,hn,hd⟩
    · exact ends_of_identical hi
    refine K.leading U ha hn hd ?_
    intro E hE J hj g hg hne δ'
    by_cases hz : g E.box.b = 0
    · obtain ⟨A,m,ho⟩ := hg.direction_of_zero hne hz
      exact H m E (hE.trans hD) _ _ _ hj hg ho δ'
    exact ends_of_stable (stable_of_limit hg.values hz)

/-- At exact zeros the lower call is always visible if the
transverse coordinate is nonzero. -/
theorem transverse {A : B.box.Axis} {m : ℕ} (S : Site B F A m) (hs : P.site S)
    (ht : Axis.Transverse S.C) : Nonempty (P.Rescaling S) := by
  obtain ⟨I⟩ := K.image hs ⟨_,ht.visible⟩ ((K.modes (K.mass S hs)).1 ht.visible)
  exact K.bounded S hs ⟨_,ht.visible⟩ I (I.chart.boundedLift ht)

end Constructions

/-- Forget the scale layout but retain the underlying box. -/
def unbundle (p : (B : Chart) → B.Scalar → Prop) (D : Box) (G : D.Scalar) : Prop :=
  ∃ (n : ℕ) (W : Scales D n), p ⟨D,n,W⟩ G

/-- The abstract calculus for the exact mode is a consequence
of the elementary constructions and the joint induction. -/
def Constructions.calculus (K : P.Constructions) : Calculus where
  eligible := unbundle P.eligible
  normalized := unbundle P.normal
  first := by
    rintro B F ⟨n,W,h⟩
    rcases K.first _ _ h with hi | ⟨U,_,hn,hd⟩
    · exact ⟨id,strictMono_id,Or.inl hi⟩
    exact ⟨id,strictMono_id,Or.inr ⟨_,_,⟨n,W,hn⟩,W.same _ _,hd.limits U.analytic U.limit,U.nonzero⟩⟩
  operations := by
    rintro B F ⟨n,W,h⟩ g A m _ _ _ he
    obtain ⟨S,hs⟩ := K.site _ _ h A m he
    refine ⟨S.C,?_,?_⟩
    · intro σ hσ hw
      have he := K.restrict (S.sub σ hσ) (K.site_sub S hs σ hσ) hw
      exact ⟨_,(S.sub σ hσ).W,he⟩
    intro ht
    obtain ⟨T⟩ := K.transverse S hs ht
    obtain ⟨u,hu,hl⟩ := T.expanded.bounded T.bounded
    exact ⟨T.D.box,T.E,T.R.field,u,T.range.dim,⟨_,T.D.W,T.normal⟩,⟨T.R.lift⟩,hl,⟨T.reference.comparison hu⟩⟩

theorem Constructions.exact (K : P.Constructions) (h : P.eligible B F) : ¬ B.box.Isolated F :=
  K.calculus.exact B.box F ⟨_,B.W,h⟩

end Hilbert16.Elimination.Language
