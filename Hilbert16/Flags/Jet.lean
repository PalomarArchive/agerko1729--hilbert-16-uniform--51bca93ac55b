module

public import Hilbert16.Flags.Adjacent
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

/-!
# Uniform finite-order jets

We keep separate bounds for the size and the derivative multiplier.
The latter is raised to the order of differentiation. The product
rule then respects both bounds. For exponentials and reciprocals
we use recursion in the order of differentiation.
-/

open Filter Asymptotics Function
open scoped Topology ContDiff

noncomputable section

namespace Hilbert16.Flags

variable {β : Type*} {g : Filter β} {t x y d e : β → ℝ} {F G : VPath β} {m k : ℕ}

abbrev jet (t : β → ℝ) (F : VPath β) (k : ℕ) (a : β) := iteratedDeriv k (F a) (t a)

abbrev cost (x d : β → ℝ) (k : ℕ) (a : β) := x a * d a ^ k

structure Jet (m : ℕ) (g : Filter β) (t : β → ℝ) (F : VPath β) (x d : β → ℝ) : Prop where
  smooth : ∀ᶠ a in g, ContDiffAt ℝ m (F a) (t a)
  bound : ∀ k ≤ m, jet t F k =O[g] cost x d k

namespace Jet

theorem at_order (h : Jet m g t F x d) (hk : k ≤ m) :
    ∀ᶠ a in g, ContDiffAt ℝ k (F a) (t a) :=
  h.smooth.mono fun _ ha => ha.of_le (by exact_mod_cast hk)

theorem mono (h : Jet m g t F x d) (hx : x =O[g] y) (hd : d =O[g] e) :
    Jet m g t F y e :=
  ⟨h.smooth,fun k hk => (h.bound k hk).trans (hx.mul (hd.pow k))⟩

theorem congr (h : Jet m g t F x d) (he : ∀ᶠ a in g, G a =ᶠ[𝓝 (t a)] F a) :
    Jet m g t G x d := by
  refine ⟨(h.smooth.and he).mono fun _ h => h.1.congr_of_eventuallyEq h.2,fun k hk => ?_⟩
  exact (h.bound k hk).congr' (he.mono fun _ h => (h.iteratedDeriv_eq k).symm) .rfl

theorem add (h : Jet m g t F x d) (h' : Jet m g t G x d) : Jet m g t (F+G) x d := by
  refine ⟨(h.smooth.and h'.smooth).mono fun _ h => h.1.add h.2,fun k hk => ?_⟩
  refine ((h.bound k hk).add (h'.bound k hk)).congr' ?_ .rfl
  filter_upwards [h.at_order hk, h'.at_order hk] with a ha hb
  exact (iteratedDeriv_add ha hb).symm

theorem neg (h : Jet m g t F x d) : Jet m g t (-F) x d := by
  refine ⟨h.smooth.mono fun _ h => h.neg, fun k hk => ?_⟩
  exact (h.bound k hk).neg_left.congr_left fun a => by simp [jet]

theorem sub (h : Jet m g t F x d) (h' : Jet m g t G x d) : Jet m g t (F-G) x d := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

theorem const_mul {c : β → ℂ} (h : Jet m g t F x d) (hc : c =O[g] y) :
    Jet m g t (fun a v => c a * F a v) (y*x) d := by
  refine ⟨h.smooth.mono fun _ h => contDiffAt_const.mul h,fun k hk => ?_⟩
  refine (hc.mul (h.bound k hk)).congr ?_ (fun _ => (mul_assoc ..).symm)
  exact fun a => (iteratedDeriv_const_mul_field (c a) (F a)).symm

theorem scaled (h : Jet m g t F x d) (c : ℂ) :
    Jet m g t (fun a v => c * F a v) x d := by
  have hc : (fun _ : β => c) =O[g] (1 : β → ℝ) :=
    isBigO_const_of_tendsto tendsto_const_nhds one_ne_zero
  simpa only [one_mul] using h.const_mul hc

theorem zero (m : ℕ) (g : Filter β) (t x d : β → ℝ) : Jet m g t 0 x d := by
  refine ⟨Eventually.of_forall fun _ => contDiffAt_const,fun k _ => ?_⟩
  exact (isBigO_zero (cost x d k) g).congr_left fun a => by simp [jet]

theorem sum {ι : Type*} {s : Finset ι} {F : ι → VPath β}
    (h : ∀ j ∈ s, Jet m g t (F j) x d) : Jet m g t (∑ j ∈ s, F j) x d := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero m g t x d
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih (fun j hj => h _ (Finset.mem_insert_of_mem hj)))

private theorem term {i : ℕ} (hi : i ≤ k) (hf : jet t F i =O[g] cost x d i)
    (hg : jet t G (k-i) =O[g] cost y d (k-i)) :
    (fun a => k.choose i * jet t F i a * jet t G (k-i) a) =O[g] cost (x*y) d k := by
  refine ((hf.const_mul_left (k.choose i : ℂ)).mul hg).congr_right fun a => ?_
  simp only [cost, Pi.mul_apply]
  rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le hi]

theorem mul (h : Jet m g t F x d) (h' : Jet m g t G y d) : Jet m g t (F*G) (x*y) d := by
  refine ⟨(h.smooth.and h'.smooth).mono fun _ h => h.1.mul h.2,fun k hk => ?_⟩
  have hs : (∑ i ∈ Finset.range (k+1),
      fun a => k.choose i * jet t F i a * jet t G (k-i) a) =O[g] cost (x*y) d k := by
    refine IsBigO.sum fun i hi => ?_
    have hl := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact term hl (h.bound _ (hl.trans hk)) (h'.bound _ ((Nat.sub_le ..).trans hk))
  refine hs.congr' ?_ .rfl
  filter_upwards [h.at_order hk,h'.at_order hk] with a ha hb
  rw [Finset.sum_apply]
  exact (iteratedDeriv_mul ha hb).symm

theorem squared (h : Jet m g t F x d) : Jet m g t (fun a v => F a v ^ 2) (square x) d := by
  have he : (fun a v => F a v ^ 2) = F*F := by ext; simp [pow_two]
  have he' : square x = x*x := by ext; simp [square,pow_two]
  rw [he,he']
  exact h.mul h

theorem exp_of (h : ∀ᶠ a in g, ContDiffAt ℝ m (F a) (t a))
    (hb : ∀ k, 0 < k → k ≤ m → jet t F k =O[g] (fun a => d a ^ k))
    (he : (fun a => Complex.exp (F a (t a))) =O[g] x) :
    Jet m g t (fun a v => Complex.exp (F a v)) x d := by
  let E := fun a v => Complex.exp (F a v)
  let H := fun a => deriv (F a)
  have hc : ∀ᶠ a in g, ContDiffAt ℝ m (E a) (t a) := h.mono fun _ ha => ha.cexp
  refine ⟨hc,fun k => ?_⟩
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    cases k with
    | zero => exact he.congr (fun _ => rfl) (fun _ => by simp [cost])
    | succ k =>
      have hkm : (k:ℕ∞ω) + 1 ≤ m := by exact_mod_cast hk
      have hH : Jet k g t H d d := by
        refine ⟨h.mono fun _ ha => ha.derivWithin hkm,fun i hi => ?_⟩
        refine (hb (i+1) (by omega) (by omega)).congr ?_ (fun _ => pow_succ' ..)
        exact fun a => congrFun (iteratedDeriv_succ' (f := F a) (n := i)) _
      have hE : Jet k g t E x d :=
        ⟨hc.mono fun _ ha => ha.of_le (by exact_mod_cast show k ≤ m by omega),
          fun i hi => ih _ (by omega) (by omega)⟩
      refine ((hE.mul hH).bound k le_rfl).congr' ?_ (Eventually.of_forall fun _ => by
        simp only [cost,Pi.mul_apply,pow_succ',mul_assoc])
      filter_upwards [h] with a ha
      have hd : ContDiffAt ℝ 1 (F a) (t a) := ha.of_le (by exact_mod_cast show 1 ≤ m by omega)
      have hEq : E a * H a =ᶠ[𝓝 (t a)] deriv (E a) :=
        (hd.eventually (by simp)).mono fun _ hd =>
          (hd.differentiableAt one_ne_zero).hasDerivAt.cexp.deriv.symm
      change iteratedDeriv k (E a * H a) (t a) = iteratedDeriv (k+1) (E a) (t a)
      rw [iteratedDeriv_succ']
      exact hEq.iteratedDeriv_eq k

theorem inv (h : Jet m g t F x d) (hn : ∀ᶠ a in g, F a (t a) ≠ 0)
    (he : (fun a => (F a (t a))⁻¹) =O[g] y) (hy : (y*x) =O[g] (1 : β → ℝ)) :
    Jet m g t F⁻¹ y d := by
  let H := fun a => deriv (F a)
  have hc : ∀ᶠ a in g, ContDiffAt ℝ m ((F a)⁻¹) (t a) :=
    (h.smooth.and hn).mono fun _ h => h.1.inv h.2
  refine ⟨hc,fun k => ?_⟩
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    cases k with
    | zero => exact he.congr (fun _ => rfl) (fun _ => by simp [cost])
    | succ k =>
      have hkm : (k:ℕ∞ω) + 1 ≤ m := by exact_mod_cast hk
      have hH : Jet k g t H (x*d) d := by
        refine ⟨h.smooth.mono fun _ ha => ha.derivWithin hkm,fun i hi => ?_⟩
        refine (h.bound (i+1) (by omega)).congr ?_ ?_
        · exact fun a => congrFun (iteratedDeriv_succ' (f := F a) (n := i)) _
        · exact fun _ => by simp [cost,pow_succ',mul_assoc]
      have hE : Jet k g t F⁻¹ y d :=
        ⟨hc.mono fun _ ha => ha.of_le (by exact_mod_cast show k ≤ m by omega),
          fun i hi => ih _ (by omega) (by omega)⟩
      have hb : (y*y*(x*d)) =O[g] (y*d) := by
        refine (hy.mul (isBigO_refl (y*d) g)).congr ?_ (fun _ => one_mul _)
        intro a; simp only [Pi.mul_apply]; ring
      have hh := (((hE.neg.mul hE).mul hH).mono hb (isBigO_refl d g)).bound k le_rfl
      refine hh.congr' ?_ (Eventually.of_forall fun _ => by
        simp only [cost,Pi.mul_apply,pow_succ',mul_assoc])
      filter_upwards [h.at_order (by omega : 1 ≤ m),hn] with a ha hn
      have hEq : -(F a)⁻¹ * (F a)⁻¹ * H a =ᶠ[𝓝 (t a)] deriv (F a)⁻¹ := by
        filter_upwards [ha.eventually (by simp),ha.continuousAt.eventually_ne hn] with v hd hn
        rw [(hd.differentiableAt one_ne_zero).hasDerivAt.inv hn |>.deriv]
        simp only [Pi.mul_apply,Pi.neg_apply,Pi.inv_apply,H]
        ring
      change iteratedDeriv k (-(F a)⁻¹ * (F a)⁻¹ * H a) (t a) =
        iteratedDeriv (k+1) (F a)⁻¹ (t a)
      rw [iteratedDeriv_succ']
      exact hEq.iteratedDeriv_eq k

end Jet
end Hilbert16.Flags
