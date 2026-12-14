module

public import Hilbert16.Elimination.Change

@[expose] public section

/-!
# Monomial factors along a sequence of charts (§8.89)

At the numerical level a unit has a nonzero limit on the
slice through the free inputs of the hits. Its factorization
need not assert any uniform lower bound on a larger domain.
Signed leading estimates upgrade this to a first coefficient.
-/

noncomputable section
open Set Filter Function Topology
namespace Hilbert16.Elimination
open Flags

structure Chart where
  box : Box
  n : ℕ
  W : Scales box n

namespace Chart
variable (B : Chart)

abbrev Scalar := B.box.Scalar
abbrev sub (σ : ℕ → ℕ) (hs : StrictMono σ) : Chart :=
  ⟨B.box.sub σ hs,B.n,⟨B.W.Z,B.W.grows,B.W.separated,B.W.seeds⟩⟩

def Unit (F : B.Scalar) (a : Exponent B.n) : Prop := B.box.Stable (B.W.normalize a F)
def Monomial (F : B.Scalar) : Prop := ∃ a, B.Unit F a

theorem basic (a : Exponent B.n) : B.Unit (B.W.monomial a) a := by
  refine ⟨1,one_ne_zero,tendsto_const_nhds.congr' (Eventually.of_forall fun q => ?_)⟩
  exact (div_self (B.W.pos _ _).ne').symm

variable {B} {D E : Chart} {F G : B.Scalar} {a b : Exponent B.n}

theorem monomial_of_stable (h : B.box.Stable F) : B.Monomial F := by
  refine ⟨0,?_⟩
  rwa [Unit,Scales.normalize_zero]

theorem Unit.mul (h : B.Unit F a) (k : B.Unit G b) : B.Unit (F*G) (a+b) := by
  apply (Box.Stable.mul h k).congr
  refine Eventually.of_forall fun q => ?_
  simp only [comp_apply,Scales.normalize,Scales.add,Pi.mul_apply,Pi.div_apply,div_mul_div_comm]

theorem Monomial.mul (h : B.Monomial F) (k : B.Monomial G) : B.Monomial (F*G) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  exact ⟨_,ha.mul hb⟩

theorem Monomial.pow (h : B.Monomial F) (k : ℕ) : B.Monomial (F^k) := by
  induction k with
  | zero => rw [pow_zero,← B.W.one]; exact ⟨0,B.basic 0⟩
  | succ k ih => rw [pow_succ]; exact ih.mul h

theorem Monomial.congr (h : B.Monomial F) (he : F ∘ B.box.slice =ᶠ[B.box.slices] G ∘ B.box.slice) :
    B.Monomial G := by
  obtain ⟨a,ha⟩ := h
  have ht : B.box.Stable (B.W.normalize a F) := ha
  exact ⟨a,ht.congr (he.mono fun q hq => congrArg (· / B.W.monomial a (B.box.slice q)) hq)⟩

def Compatible (B D : Chart) (R : B.box.Change D.box) : Prop :=
  ∀ a, D.Monomial (B.W.monomial a ∘ R.map)

theorem Compatible.pull {R : B.box.Change D.box} (hc : B.Compatible D R) (h : B.Monomial F) :
    D.Monomial (F ∘ R.map) := by
  obtain ⟨a,ha⟩ := h
  refine ((hc a).mul (monomial_of_stable (B := D) (R.pull ha))).congr ?_
  exact Eventually.of_forall fun _ => mul_div_cancel₀ _ (B.W.pos _ _).ne'

theorem Compatible.compose {R : B.box.Change D.box} {S : D.box.Change E.box}
    (hr : B.Compatible D R) (hs : D.Compatible E S) : B.Compatible E (R.compose S) :=
  fun a => hs.pull (hr a)

theorem compatible_sub (B : Chart) (σ : ℕ → ℕ) (hs : StrictMono σ) :
    B.Compatible (B.sub σ hs) (Box.Change.subseq B.box σ hs) :=
  fun a => ⟨a,(B.sub σ hs).basic a⟩

theorem Unit.first (h : B.Unit F a) (he : B.W.Asymptotic (B.W.normalize a F)) :
    ∃ H : B.W.First F, H.order = a ∧ H.coeff B.box.b ≠ 0 := by
  obtain ⟨c,hc,ht⟩ := h
  have hb := Box.bounded_slice (G := B.W.normalize a F)
    (ht.abs.eventually (eventually_le_nhds (lt_add_one _)))
  obtain ⟨g,hg,hu⟩ := he.bounded hb
  have h₁ := ht.comp (tendsto_id.prodMk B.box.hy)
  have h₂ := hu.self_of_nhds.comp B.box.hits
  have hn : g B.box.b ≠ 0 := (tendsto_nhds_unique h₁ h₂) ▸ hc
  exact ⟨⟨a,g,hg,fun hz => hn hz.self_of_nhds,hu⟩,rfl,hn⟩

/-- A visible answer for a coefficient function produces the
exact real centre map used for the bounded lift. -/
theorem image {S : Box} {F : S.Scalar} {A : S.Axis} {m : ℕ} {C : A.Contacts F m}
    (R : A.rest.Change D.box) (h : D.Monomial (C.H ∘ R.map))
    (he : ∀ a, D.Unit (C.H ∘ R.map) a → D.W.Asymptotic (D.W.normalize a (C.H ∘ R.map))) :
    ∃ I : Box.Axis.CentreImage C D.box, I.σ = R.σ ∧ I.forward = R.map ∧
      (∃ a, I.width = D.W.monomial a) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨H,_,hh⟩ := ha.first (he a ha)
  let I : Box.Axis.CentreImage C D.box := ⟨_,R.inc,_,R.hit,R.large,_,D.W,H,hh⟩
  exact ⟨I,rfl,rfl,⟨I.order,rfl⟩⟩

end Chart
end Hilbert16.Elimination
