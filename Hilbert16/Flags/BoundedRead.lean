module

public import Hilbert16.Flags.CoordinateDivision
public import Hilbert16.Flags.NegativeShifts

@[expose] public section

/-!
# Bounded regular expressions are analytic in small monomials

After the incompatible negative shifts have been removed,
some common power of a largest generator makes every
remaining shift nonnegative. Divide each analytic function
in that one coordinate. The remainder has nonnegative
shift and the finite Taylor polynomial has fewer generators.
-/

noncomputable section
open Set Filter Function Topology
open scoped Classical
namespace Hilbert16.Flags.Generated.Generators
variable {P I : Type} {n : ℕ} (A : Generators n P I)

theorem common_power [Fintype P] [Fintype I] [Nonempty I] (h : ∀ p, A.reaches p) :
    ∃ i : I, ∃ m : ℕ, ∀ p, 0 ≤ A.shift p + m • A.step i := by
  obtain ⟨i,hi⟩ := Finite.exists_max A.step
  have hh : ∀ᶠ m : ℕ in atTop, ∀ p, 0 ≤ A.shift p + m • A.step i := by
    refine eventually_all.mpr fun p => ?_
    obtain ⟨w,hw⟩ := h p
    have he : A.advance w ≤ w.length • A.step i := by
      unfold advance
      have hu := List.sum_le_length_nsmul (w.map A.step) (A.step i) (by
        intro x hx
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
        exact hi j)
      rwa [List.length_map] at hu
    filter_upwards [eventually_ge_atTop w.length] with k hk
    exact hw.trans (add_le_add_right (he.trans (nsmul_le_nsmul_left (A.pos i).le hk)) _)
  exact ⟨i,hh.exists⟩

def remainder (i : I) (m : ℕ) : Generators n P I :=
  ⟨fun p => A.shift p + m • A.step i,A.step,A.pos⟩

def polynomial (i : I) (m : ℕ) : Generators n (P × Fin m) (Others i) :=
  ⟨fun p => A.shift p.1 + p.2.val • A.step i,fun j => A.step j.val,fun j => A.pos j.val⟩

end Hilbert16.Flags.Generated.Generators

namespace Hilbert16.Elimination.Scales
open Flags Flags.Generated
variable {B : Box} {n : ℕ} {D : Scales B n} {P I : Type} [Fintype P] [Fintype I]
  (A : Generators n P I) {F : P → Space B.Y I ℝ → ℝ}

theorem monomial_pow (D : Scales B n) (a : Exponent n) (m : ℕ) :
    D.monomial (m • a) = D.monomial a ^ m := map_pow D.character (.ofAdd a) m

theorem split_coordinate (hD : D.Analytic) (hf : ∀ p, AnalyticAt ℝ (F p) (B.b,0))
    (i : I) (m : ℕ) :
    ∃ (L : P × Fin m → Space B.Y (Others i) ℝ → ℝ) (R : P → Space B.Y I ℝ → ℝ),
    (∀ p, AnalyticAt ℝ (L p) (B.b,0)) ∧ (∀ p, AnalyticAt ℝ (R p) (B.b,0)) ∧
      D.generated A F =ᶠ[B.nearby] D.generated (A.polynomial i m) L + D.generated (A.remainder i m) R := by
  choose L R hL hR he using fun p => divide i (hf p) m
  refine ⟨fun p => L p.1 p.2,R,fun p => hL p.1 p.2,hR,?_⟩
  have hu := (D.args_limit hD A.pos).eventually (eventually_all.mpr he)
  filter_upwards [hu] with q hq
  simp only [generated_eq_sum,Pi.add_apply,Finset.sum_apply,Pi.mul_apply,comp_apply,
    Fintype.sum_prod_type]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hq p,mul_add,Finset.mul_sum]
  simp only [Generators.polynomial,Generators.remainder,add,monomial_pow,Pi.mul_apply,Pi.pow_apply,
    mul_assoc]
  rfl

private theorem read_by_card (hD : D.Analytic) (d : ℕ) :
    ∀ {P I : Type} [Fintype P] [Fintype I] (A : Generators n P I) {F : P → Space B.Y I ℝ → ℝ},
      Fintype.card I = d → (∀ p, AnalyticAt ℝ (F p) (B.b,0)) →
        B.BoundedValues (D.generated A F) → D.AnalyticRead (D.generated A F) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro P I hP hI A F hd hf hb
    let T := A.select A.reaches
    let G := fun p : {p // A.reaches p} => F p.val
    have hg (p) : AnalyticAt ℝ (G p) (B.b,0) := hf p.val
    have hr (p) : T.reaches p := p.2
    have he : D.generated T G =ᶠ[B.nearby] D.generated A F := discard_negative A hD hf hb
    have hbg := hb.congr (he.symm.filter_mono B.ranges_le_nearby)
    refine AnalyticRead.congr ?_ he
    rcases isEmpty_or_nonempty I with h | h
    · refine AnalyticRead.of_nonneg T hg fun p => ?_
      obtain ⟨w,hw⟩ := hr p
      cases w with
      | nil => simpa only [Generators.index,Generators.advance,List.map_nil,List.sum_nil,add_zero] using hw
      | cons i _ => exact isEmptyElim i
    obtain ⟨i,m,hm⟩ := T.common_power hr
    obtain ⟨L,R,hL,hR,hf⟩ := split_coordinate T hD hg i m
    have he : D.AnalyticRead (D.generated (T.remainder i m) R) := AnalyticRead.of_nonneg _ hR hm
    have hl : B.BoundedValues (D.generated (T.polynomial i m) L) := by
      refine (hbg.sub (he.bounded hD)).congr ?_
      filter_upwards [hf.filter_mono B.ranges_le_nearby] with q hq
      simp [hq]
    have hlt : Fintype.card (Others i) < d := hd ▸ Fintype.card_subtype_lt (x := i) (not_not.mpr rfl)
    exact ((ih _ hlt _ rfl hL hl).add he).congr hf.symm

theorem Regular.read {f : B.Scalar} (hf : D.Regular f) (hD : D.Analytic) (hb : B.BoundedValues f) :
    D.AnalyticRead f := by
  obtain ⟨P,I,hP,hI,A,F,hF,he⟩ := hf
  have ha := hb.congr (he.symm.filter_mono B.ranges_le_nearby)
  exact (read_by_card hD _ A rfl hF ha).congr he

theorem analyticRead_iff (hD : D.Analytic) (f : B.Scalar) :
    D.AnalyticRead f ↔ D.Regular f ∧ B.BoundedValues f :=
  ⟨fun h => ⟨h.regular,h.bounded hD⟩,fun h => h.1.read hD h.2⟩

theorem Regular.normalize_read {f : B.Scalar} (hf : D.Regular f) (hD : D.Analytic) (H : D.First f) :
    D.AnalyticRead (D.normalize H.order f) :=
  (hf.normalize H.order).read hD (Box.bounded_of_limit H.limit.self_of_nhds)

end Hilbert16.Elimination.Scales
