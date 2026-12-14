module

public import Hilbert16.Flags.AnalyticRead

@[expose] public section

/-!
# Removing shifts which no word can bring to nonnegative order

Any such term precedes every possible term of the other
shifts. In a bounded total their combined coefficient array
vanishes and the full discarded sum is locally zero.
-/

noncomputable section
open Set Filter Function Metric Topology
open scoped Classical
namespace Hilbert16.Flags.Generated.Generators
variable {n : ℕ} {P I : Type} (A : Generators n P I)

def reaches (p : P) : Prop := ∃ w, 0 ≤ A.index (p,w)

def select (s : P → Prop) : Generators n {p // s p} I :=
  ⟨fun p => A.shift p,A.step,A.pos⟩

theorem advance_nonneg (w : List I) : 0 ≤ A.advance w := by
  induction w with
  | nil => exact le_rfl
  | cons i _ ih => exact add_nonneg (A.pos i).le ih

theorem excluded_lt {p q : P} (hp : ¬ A.reaches p) (hq : A.reaches q) (u v : List I) :
    A.index (p,u) < A.index (q,v) := by
  obtain ⟨w,hw⟩ := hq
  have hu : A.index (p,u) + A.advance w < 0 := by
    have h : A.index (p,u++w) < 0 := lt_of_not_ge (fun h => hp ⟨u++w,h⟩)
    simpa only [index,advance,List.map_append,List.sum_append,add_assoc] using h
  have hv : A.shift q ≤ A.index (q,v) := le_add_of_nonneg_right (A.advance_nonneg _)
  exact ((add_lt_add_iff_right _).mp (hu.trans_le hw)).trans_le hv

end Hilbert16.Flags.Generated.Generators

namespace Hilbert16.Elimination.Scales
open Flags Flags.Generated
variable {B : Box} {n : ℕ} {P I : Type} [Fintype P] [Fintype I]
  (D : Scales B n) (A : Generators n P I) {F : P → Space B.Y I ℝ → ℝ}
  (T : Flags.Generated.Expansion B.b F)

theorem coeff_outside {a : Exponent n} (h : a ∉ range A.index) : T.coeff A a = 0 := by
  have he : A.terms a = ∅ := by
    ext u
    simpa using (show A.index u ≠ a from fun he => h ⟨u,he⟩)
  simp [Flags.Generated.Expansion.coeff,he]

theorem first_index (h : T.array A ≠ 0) : ∃ H : D.First (D.generated A F), H.order ∈ range A.index := by
  obtain ⟨a,hn,hz⟩ := Series.exists_leading h
  have he : ¬ T.coeff A a =ᶠ[𝓝 B.b] 0 :=
    fun he => hn ((AnalyticGerm.of_eq_zero (T.center A a)).mpr he)
  have ht : B.Converges (D.normalize a (D.generated A F)) (T.coeff A a) := by
    rw [normalize_generated]
    filter_upwards [ball_mem_nhds B.b T.pos] with y hy
    exact T.scaled_limit A D.character (fun _ he => D.small he y) hy tendsto_snd hz
  exact ⟨⟨a,_,T.center A a,he,ht⟩,by_contra fun h => he (by rw [coeff_outside A T h])⟩

include T in
theorem before_index {a : Exponent n} (h : ∀ u, a < A.index u) :
    B.Small (D.normalize a (D.generated A F)) := by
  have he (e) (hl : e ≤ a) : T.coeff A e = 0 :=
    coeff_outside A T (by rintro ⟨u,rfl⟩; exact (h u).not_ge hl)
  have hz (e) (hl : e < a) : (T.array A).coeff e = 0 :=
    (AnalyticGerm.of_eq_zero (T.center A e)).mpr (by rw [he e hl.le])
  rw [normalize_generated]
  filter_upwards [ball_mem_nhds B.b T.pos] with y hy
  simpa only [he a le_rfl,Pi.zero_apply] using
    T.scaled_limit A D.character (fun _ he => D.small he y) hy tendsto_snd hz

variable {D}

theorem discard_negative (hD : D.Analytic) (hf : ∀ p, AnalyticAt ℝ (F p) (B.b,0))
    (hb : B.BoundedValues (D.generated A F)) :
    D.generated (A.select A.reaches) (fun p => F p.val) =ᶠ[B.nearby] D.generated A F := by
  let U := A.select A.reaches
  let V := A.select (fun p => ¬ A.reaches p)
  let G := fun p : {p // A.reaches p} => F p.val
  let J := fun p : {p // ¬ A.reaches p} => F p.val
  have he : D.generated U G + D.generated V J = D.generated A F := by
    funext q
    exact Fintype.sum_subtype_add_sum_subtype A.reaches
      (fun p => D.monomial (A.shift p) q * F p (D.args A.step q))
  obtain ⟨T⟩ := exists_expansion (F := J) (fun p => hf p.val)
  have hz : T.array V = 0 := by
    by_contra hn
    obtain ⟨H,⟨⟨p,w⟩,hp⟩⟩ := D.first_index V T hn
    have hneg : H.order < 0 := hp ▸ lt_of_not_ge (fun h => p.2 ⟨w,h⟩)
    obtain ⟨S⟩ := exists_expansion (F := G) (fun p => hf p.val)
    have hh : B.Small (D.normalize H.order (D.generated U G)) := by
      apply D.before_index U S
      rintro ⟨q,v⟩
      rw [← hp]
      exact A.excluded_lt p.2 q.2 w v
    have ht : B.Converges (D.normalize H.order (D.generated A F)) H.coeff := by
      rw [← he]
      filter_upwards [hh,H.limit] with y hy hu
      simpa only [normalize,Pi.div_def,Pi.add_apply,add_div,zero_add] using hy.add hu
    let L : D.First (D.generated A F) := ⟨H.order,H.coeff,H.analytic,H.nonzero,ht⟩
    exact hneg.not_ge (L.nonneg hb)
  rw [← he]
  filter_upwards [D.generated_vanishes V hD T hz] with q hq
  simp only [Pi.add_apply,hq,Pi.zero_apply,add_zero]
  rfl

end Hilbert16.Elimination.Scales
