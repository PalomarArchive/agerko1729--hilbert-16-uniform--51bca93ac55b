module

public import Hilbert16.Curve
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Persistence of real roots on analytic coefficient loci

For each degree bound we construct finitely many analytic functions of
the coefficients. At any real root, one of these functions vanishes and
the root persists locally along that zero set. Simple roots persist on
the full space. For a multiple root we use the common zeros of the
polynomial and its derivative and branch on degrees in pseudo-division.
This is the polynomial step in local finiteness of isolated analytic zeros.
-/

open Set Filter Topology

namespace Hilbert16
namespace WeierstrassPoly

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The finite analytic loci on which the indicated solutions persist.
Only a local conclusion along each locus is required. -/
def Persists (Z : E → ℝ → Prop) : Prop :=
  ∃ S : Finset (E → ℝ), (∀ g ∈ S, ∀ c, AnalyticAt ℝ g c) ∧
    ∀ c t, Z c t → ∃ g ∈ S, g c = 0 ∧
      ∀ U ∈ 𝓝 t, ∀ᶠ d in 𝓝 c, g d = 0 → ∃ s ∈ U, Z d s

namespace Persists

variable {Z W : E → ℝ → Prop}

lemma congr (h : Persists Z) (he : ∀ c t, Z c t ↔ W c t) : Persists W := by
  have : Z = W := funext fun c => funext fun t => propext (he c t)
  rwa [← this]

lemma unconditionally (h : ∀ c t, Z c t → ∀ U ∈ 𝓝 t, ∀ᶠ d in 𝓝 c, ∃ s ∈ U, Z d s) :
    Persists Z := by
  classical
  refine ⟨{fun _ => 0}, ?_, fun c t ht => ⟨_, Finset.mem_singleton_self _, rfl, ?_⟩⟩
  · intro g hg c
    rw [Finset.mem_singleton.mp hg]
    exact analyticAt_const
  · exact fun U hU => (h c t ht U hU).mono fun d hd _ => hd

lemma union (h : Persists Z) (h' : Persists W) : Persists (fun c t => Z c t ∨ W c t) := by
  classical
  obtain ⟨S, hS, hs⟩ := h
  obtain ⟨T, hT, ht⟩ := h'
  refine ⟨S ∪ T, fun g hg => (Finset.mem_union.mp hg).elim (hS g) (hT g), ?_⟩
  rintro c t (hz | hw)
  · obtain ⟨g, hg, hg0, hnear⟩ := hs c t hz
    refine ⟨g, Finset.mem_union_left _ hg, hg0, fun U hU => ?_⟩
    filter_upwards [hnear U hU] with d hd hgd
    obtain ⟨s, hs, h⟩ := hd hgd
    exact ⟨s, hs, Or.inl h⟩
  · obtain ⟨g, hg, hg0, hnear⟩ := ht c t hw
    refine ⟨g, Finset.mem_union_right _ hg, hg0, fun U hU => ?_⟩
    filter_upwards [hnear U hU] with d hd hgd
    obtain ⟨s, hs, h⟩ := hd hgd
    exact ⟨s, hs, Or.inr h⟩

lemma restrict_zero (h : Persists Z) {f : E → ℝ} (ha : ∀ c, AnalyticAt ℝ f c) :
    Persists (fun c t => f c = 0 ∧ Z c t) := by
  classical
  obtain ⟨S, hS, hs⟩ := h
  let G := fun (g : E → ℝ) (c : E) => f c ^ 2 + g c ^ 2
  refine ⟨S.image G, ?_, ?_⟩
  · intro g hg c
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hg
    exact ((ha c).fun_pow 2).add ((hS k hk c).fun_pow 2)
  · rintro c t ⟨hf, hz⟩
    obtain ⟨g, hg, hg0, hnear⟩ := hs c t hz
    refine ⟨G g, Finset.mem_image_of_mem _ hg, by simp [G, hf, hg0], fun U hU => ?_⟩
    filter_upwards [hnear U hU] with d hd hgd
    change f d ^ 2 + g d ^ 2 = 0 at hgd
    have hf' : f d = 0 := by nlinarith [sq_nonneg (g d)]
    have hg' : g d = 0 := by simpa [hf'] using hgd
    obtain ⟨s, hs, h⟩ := hd hg'
    exact ⟨s, hs, hf', h⟩

lemma restrict_ne (h : Persists Z) {f : E → ℝ} (ha : ∀ c, AnalyticAt ℝ f c) :
    Persists (fun c t => f c ≠ 0 ∧ Z c t) := by
  obtain ⟨S, hS, hs⟩ := h
  refine ⟨S, hS, ?_⟩
  rintro c t ⟨hf, hz⟩
  obtain ⟨g, hg, hg0, hnear⟩ := hs c t hz
  refine ⟨g, hg, hg0, fun U hU => ?_⟩
  filter_upwards [hnear U hU, (ha c).continuousAt.eventually_ne hf] with d hd hfd hgd
  obtain ⟨s, hs, h⟩ := hd hgd
  exact ⟨s, hs, hfd, h⟩

end Persists

/-- The coefficient functions are truncated at the specified number of terms. -/
structure Coeff (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  c : ℕ → E → ℝ
  analytic : ∀ k x, AnalyticAt ℝ (c k) x

namespace Coeff

variable (P Q : Coeff E)

def eval (n : ℕ) (x : E) (t : ℝ) : ℝ := ∑ k ∈ Finset.range n, P.c k x * t ^ k

@[simp] lemma eval_zero (x : E) (t : ℝ) : P.eval 0 x t = 0 := by simp [eval]

lemma eval_succ (n : ℕ) (x : E) (t : ℝ) :
    P.eval (n + 1) x t = P.eval n x t + P.c n x * t ^ n :=
  Finset.sum_range_succ _ n

lemma analytic_eval (n : ℕ) (z : E × ℝ) :
    AnalyticAt ℝ (fun w : E × ℝ => P.eval n w.1 w.2) z :=
  (Finset.range n).analyticAt_fun_sum fun k _ =>
    ((P.analytic k z.1).comp analyticAt_fst).mul (analyticAt_snd.fun_pow k)

def deriv : Coeff E where
  c k x := P.c (k + 1) x * ((k + 1 : ℕ) : ℝ)
  analytic k x := (P.analytic (k + 1) x).mul analyticAt_const

lemma hasDerivAt (n : ℕ) (x : E) (t : ℝ) :
    HasDerivAt (P.eval (n + 1) x) (P.deriv.eval n x t) t := by
  induction n with
  | zero =>
    have he : P.eval 1 x = fun _ => P.c 0 x := by funext s; simp [eval]
    rw [eval_zero, he]
    exact hasDerivAt_const _ _
  | succ n ih =>
    have he : P.eval (n + 1 + 1) x = fun t => P.eval (n + 1) x t + P.c (n + 1) x * t ^ (n + 1) :=
      funext (P.eval_succ _ x)
    rw [he, eval_succ]
    refine (ih.add ((hasDerivAt_pow _ t).const_mul _)).congr_deriv ?_
    simp [deriv, mul_assoc]

/-- Multiplication by the variable. -/
def shift : Coeff E where
  c k := match k with
    | 0 => fun _ => 0
    | i + 1 => P.c i
  analytic k x := by cases k with
    | zero => exact analyticAt_const
    | succ k => exact P.analytic k x

lemma eval_shift (n : ℕ) (x : E) (t : ℝ) :
    P.shift.eval (n + 1) x t = t * P.eval n x t := by
  unfold eval
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [shift, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pow_succ]
  ring

lemma exists_shift {k n : ℕ} (h : k ≤ n) :
    ∃ R : Coeff E, R.c n = P.c k ∧
      ∀ x t, P.eval (k + 1) x t = 0 → R.eval (n + 1) x t = 0 := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨P, rfl, fun _ _ h => h⟩
  | succ n h ih =>
    obtain ⟨R, hR, h0⟩ := ih
    refine ⟨R.shift, hR, fun x t ht => ?_⟩
    rw [eval_shift, h0 x t ht, mul_zero]

/-- One step of pseudo-division, with matched top degrees. -/
def cancelTop (n : ℕ) : Coeff E where
  c k x := Q.c n x * P.c k x - P.c n x * Q.c k x
  analytic k x := ((Q.analytic n x).mul (P.analytic k x)).sub
    ((P.analytic n x).mul (Q.analytic k x))

lemma eval_cancelTop (n : ℕ) (x : E) (t : ℝ) :
    (P.cancelTop Q n).eval n x t =
      Q.c n x * P.eval (n + 1) x t - P.c n x * Q.eval (n + 1) x t := by
  rw [eval_succ, eval_succ]
  have he : (P.cancelTop Q n).eval n x t = Q.c n x * P.eval n x t - P.c n x * Q.eval n x t := by
    unfold eval
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [cancelTop]
    ring
  rw [he]
  ring

lemma simple [FiniteDimensional ℝ E] (n : ℕ) :
    Persists (fun x t => P.deriv.eval n x t ≠ 0 ∧ P.eval (n + 1) x t = 0) := by
  let f := fun z : E × ℝ => P.eval (n + 1) z.1 z.2
  let U := {z : E × ℝ | P.deriv.eval n z.1 z.2 ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun
    (continuous_iff_continuousAt.mpr fun z => (P.deriv.analytic_eval n z).continuousAt)
    continuous_const
  let Z := {z | z ∈ U ∧ f z = 0}
  let p : Z → E := fun z => z.val.1
  have hp : IsLocalHomeomorph p := by
    apply regular_isLocalHomeomorph_fst hU (fun z _ => (P.analytic_eval (n + 1) z).contDiffAt)
    intro z hz
    have h := ((P.hasDerivAt n z.1 z.2).hasFDerivAt_equiv hz.1).fderiv
    change Function.Bijective (fderiv ℝ (P.eval (n + 1) z.1) z.2)
    rw [h]
    exact ContinuousLinearEquiv.bijective _
  apply Persists.unconditionally
  intro c t hct I hI
  let z : Z := ⟨(c, t), hct⟩
  have ht : {s : Z | s.val.2 ∈ I} ∈ 𝓝 z :=
    (continuous_snd.comp continuous_subtype_val).continuousAt hI
  filter_upwards [hp.isOpenMap.image_mem_nhds ht] with d hd
  obtain ⟨s, hs, rfl⟩ := hd
  exact ⟨s.val.2, hs, s.property⟩

/-- Common roots, with the second polynomial of exact degree `k`. -/
def common (k n : ℕ) (x : E) (t : ℝ) :=
  Q.c k x ≠ 0 ∧ Q.eval (k + 1) x t = 0 ∧ P.eval n x t = 0

/-- Reduce a pair with one known degree to single polynomials bounded
by that degree. The degree of the other polynomial is unrestricted.
Pseudo-division shortens it one term at a time. Below the known degree,
either its last coefficient vanishes or the two polynomials can be swapped. -/
lemma persists_common (k : ℕ)
    (hs : ∀ j ≤ k, ∀ R : Coeff E, Persists (fun x t => R.eval (j + 1) x t = 0))
    (n : ℕ) : Persists (P.common Q k n) := by
  induction k using Nat.strong_induction_on generalizing P Q n with
  | h k ih =>
    induction n generalizing P with
    | zero =>
      apply ((hs k le_rfl Q).restrict_ne (Q.analytic k)).congr
      simp [common]
    | succ n ihn =>
      by_cases hk : k ≤ n
      · obtain ⟨R, hr, hr'⟩ := Q.exists_shift hk
        apply (ihn (P.cancelTop R n)).congr
        intro x t
        unfold common
        by_cases hq : Q.c k x = 0
        · simp [hq]
        by_cases ht : Q.eval (k + 1) x t = 0
        · simp [eval_cancelTop, hr, hr' x t ht, hq, ht]
        · simp [ht]
      · have hn : n < k := lt_of_not_ge hk
        have h₀ := (ihn P).restrict_zero (P.analytic n)
        have h₁ := (ih n hn Q P (fun j hj => hs j (hj.trans hn.le)) (k + 1)).restrict_ne
          (Q.analytic k)
        apply (h₀.union h₁).congr
        intro x t
        by_cases hp : P.c n x = 0
        · simp [common, P.eval_succ n, hp]
        · simp only [common, hp, false_and, false_or]
          tauto

/-- Real roots persist locally along finitely many analytic coefficient
loci, including at parameter values where the degree drops. -/
theorem persists_roots [FiniteDimensional ℝ E] (n : ℕ) :
    Persists (fun x t => P.eval (n + 1) x t = 0) := by
  induction n using Nat.strong_induction_on generalizing P with
  | h n ih =>
    cases n with
    | zero =>
      have hu : Persists (fun (_ : E) (_ : ℝ) => True) :=
        Persists.unconditionally fun _ t _ U hU =>
          Eventually.of_forall fun _ => ⟨t, mem_of_mem_nhds hU, trivial⟩
      apply (hu.restrict_zero (P.analytic 0)).congr
      simp [eval]
    | succ k =>
      have h₀ := (ih k (by omega) P).restrict_zero (P.analytic (k + 1))
      have h₁ := P.simple (k + 1)
      have h₂ := P.persists_common P.deriv k (fun j hj R => ih j (by omega) R) (k + 1 + 1)
      apply (h₀.union (h₁.union h₂)).congr
      intro x t
      by_cases hc : P.c (k + 1) x = 0
      · simp only [common, P.eval_succ (k + 1), hc, zero_mul, add_zero]
        tauto
      · have hd : P.deriv.c k x ≠ 0 := mul_ne_zero hc (Nat.cast_ne_zero.mpr (by omega))
        simp only [common, hc, false_and, false_or]
        tauto

end Coeff

def monic (m : ℕ) : Coeff (Fin m → ℝ) where
  c k := if h : k < m then fun c => c ⟨k, h⟩ else fun _ => 1
  analytic k x := by
    split_ifs with h
    · exact (ContinuousLinearMap.proj (R := ℝ) (⟨k, h⟩ : Fin m)).analyticAt x
    · exact analyticAt_const

lemma eval_monic (m : ℕ) (c : Fin m → ℝ) (t : ℝ) :
    (monic m).eval (m + 1) c t = t ^ m + ∑ i : Fin m, c i * t ^ i.val := by
  rw [Coeff.eval_succ, Coeff.eval, ← Fin.sum_univ_eq_sum_range]
  simp [monic, add_comm]

end

end WeierstrassPoly

/-- Along one of finitely many analytic coefficient loci through its
coefficient tuple, every real root of a monic polynomial persists. -/
theorem monic_root_survival (m : ℕ) :
    ∃ (n : ℕ) (g : Fin n → (Fin m → ℝ) → ℝ), (∀ i z, AnalyticAt ℝ (g i) z) ∧
      ∀ c t, t ^ m + ∑ i : Fin m, c i * t ^ i.val = 0 →
        ∃ i, g i c = 0 ∧ ∀ U ∈ 𝓝 t, ∀ᶠ d in 𝓝 c, g i d = 0 →
          ∃ s ∈ U, s ^ m + ∑ j : Fin m, d j * s ^ j.val = 0 := by
  classical
  obtain ⟨S, hS, hs⟩ := (WeierstrassPoly.monic m).persists_roots m
  simp_rw [WeierstrassPoly.eval_monic] at hs
  let e := Fintype.equivFin ↥S
  refine ⟨Fintype.card ↥S, fun j => (e.symm j).val, fun j => hS _ (e.symm j).property, ?_⟩
  intro c t hct
  obtain ⟨g, hg, hgc, hgt⟩ := hs c t hct
  refine ⟨e ⟨g, hg⟩, ?_⟩
  simpa only [Equiv.symm_apply_apply] using And.intro hgc hgt

/-- A fixed monic polynomial has finitely many real roots. -/
theorem finite_monic_roots {m : ℕ} (c : Fin m → ℝ) :
    {t : ℝ | t ^ m + ∑ i : Fin m, c i * t ^ i.val = 0}.Finite := by
  let p : Polynomial ℝ := Polynomial.X ^ m + ∑ i : Fin m, Polynomial.monomial i.val (c i)
  have hc : p.coeff m = 1 := by
    have hi (i : Fin m) : (Polynomial.monomial i.val (c i)).coeff m = 0 := by
      simp [Polynomial.coeff_monomial, i.isLt.ne]
    simp [p, Polynomial.finsetSum_coeff, hi]
  have hp : p ≠ 0 := by intro h; simp [h] at hc
  have he (t : ℝ) : p.eval t = t ^ m + ∑ i : Fin m, c i * t ^ i.val := by
    simp [p, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  simpa only [Polynomial.IsRoot, he] using Polynomial.finite_setOfPred_isRoot hp

end Hilbert16
