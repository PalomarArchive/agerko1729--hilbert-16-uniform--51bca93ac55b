module

public import Hilbert16.Flags.Reduction
public import Mathlib.Order.WellFounded

@[expose] public section

/-!
# Termination of logarithmic insertions

Each free residual of a conversion is at most of the order of the
logarithm of its parent. Two steps down a chain of such residuals
remove an entire exponential level, with no multiplicative constant.
Only finitely many original dependent nodes need to be used as
references for the conversion tests.
-/

open Filter Asymptotics Set Function
open scoped Topology

namespace Hilbert16.Flags

variable {α : Type*} {l : Filter α} {w x y z : α → ℝ}

noncomputable abbrev log (x : α → ℝ) : α → ℝ := Real.log ∘ x

theorem grows_log (hx : Tendsto x l atTop) : Tendsto (log x) l atTop :=
  Real.tendsto_log_atTop.comp hx

theorem log_littleO (hx : Tendsto x l atTop) : log x =o[l] x :=
  Real.isLittleO_log_id_atTop.comp_tendsto hx

theorem eventually_lt (h : x =o[l] y) (hy : Tendsto y l atTop) :
    ∀ᶠ a in l, x a < y a := by
  filter_upwards [hy.eventually_gt_atTop 0, h.bound (by norm_num : (0 : ℝ) < 1/2)]
    with a ha ha'
  simp only [Real.norm_eq_abs, abs_of_pos ha] at ha'
  linarith [le_abs_self (x a)]

theorem not_littleO_self [l.NeBot] (hx : Tendsto x l atTop) : ¬ x =o[l] x := by
  intro h
  obtain ⟨a, ha⟩ := (eventually_lt h hx).exists
  exact ha.false

theorem bigO_of_eventuallyLE (hx : Tendsto x l atTop) (h : x ≤ᶠ[l] y) : x =O[l] y := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [hx.eventually_gt_atTop 0, h] with a ha he
  simpa only [one_mul, Real.norm_eq_abs, abs_of_pos ha, abs_of_pos (ha.trans_le he)]

theorem log_bigO_of_le (hx : Tendsto x l atTop) (h : x ≤ᶠ[l] y) : log x =O[l] log y := by
  refine bigO_of_eventuallyLE (grows_log hx) ?_
  filter_upwards [hx.eventually_gt_atTop 0, h] with a ha he
  exact Real.log_le_log ha he

/-- One-sided height comparison. -/
def Below (l : Filter α) (x y : α → ℝ) : Prop :=
  ∃ h : ℕ, ∀ᶠ a in l, x a ≤ Real.exp^[h] (y a)

def SameHeight (l : Filter α) (x y : α → ℝ) : Prop :=
  Below l x y ∧ Below l y x

theorem Below.of_le (h : x ≤ᶠ[l] y) : Below l x y := ⟨0, h⟩

theorem Below.trans (hxy : Below l x y) (hyz : Below l y z) : Below l x z := by
  obtain ⟨i, hi⟩ := hxy
  obtain ⟨j, hj⟩ := hyz
  refine ⟨i + j, ?_⟩
  filter_upwards [hi, hj] with a hx hy
  rw [iterate_add_apply]
  exact hx.trans (Real.exp_monotone.iterate i hy)

theorem sameHeight_equivalence (l : Filter α) : Equivalence (SameHeight l) :=
  ⟨fun _ => ⟨Below.of_le .rfl, Below.of_le .rfl⟩, fun h => ⟨h.2, h.1⟩,
    fun h h' => ⟨h.1.trans h'.1, h'.2.trans h.2⟩⟩

theorem SameHeight.between (h : SameHeight l x z) (hxy : x ≤ᶠ[l] y) (hyz : y ≤ᶠ[l] z) :
    SameHeight l x y :=
  ⟨Below.of_le hxy, (Below.of_le hyz).trans h.2⟩

/-- The test for converting a free node `x` relative to a dependent node `d`.
On an ultrafilter the second condition follows whenever the desired
logarithmic separation fails. -/
def Requires (l : Filter α) (d x : α → ℝ) : Prop :=
  Below l x d ∧ log d =O[l] log x

theorem Requires.trans (hxy : Requires l x y) (hyz : Requires l y z) : Requires l x z :=
  ⟨hyz.1.trans hxy.1, hxy.2.trans hyz.2⟩

theorem Requires.refl (l : Filter α) (x : α → ℝ) : Requires l x x :=
  ⟨Below.of_le .rfl, isBigO_refl _ _⟩

/-- Along a chain, two logarithmic conversions suffice to move down one
exponential level. -/
theorem descend_tower {f : ℕ → α → ℝ} (hg : ∀ n, Tendsto (f n) l atTop)
    (ho : ∀ n, f (n+1) =O[l] log (f n)) {d : α → ℝ} {n : ℕ}
    (h : Below l (f n) d) : ∃ m, f m ≤ᶠ[l] d := by
  obtain ⟨k, hk⟩ := h
  induction k generalizing n with
  | zero => exact ⟨n, hk⟩
  | succ k ih =>
    have hsmall := ((ho (n+1)).trans_isLittleO (log_littleO (hg (n+1)))).trans_isBigO (ho n)
    apply ih (n := n+1+1)
    filter_upwards [hk, eventually_lt hsmall (grows_log (hg n)), (hg n).eventually_gt_atTop 0]
      with a ha hs hp
    rw [iterate_succ_apply'] at ha
    exact hs.le.trans ((Real.log_le_iff_le_exp hp).mpr ha)

/-- A conversion at a tested node produces at most one descendant. -/
def Descendant (l : Filter α) (D : Finset (α → ℝ)) (y x : α → ℝ) : Prop :=
  Tendsto x l atTop ∧ y =O[l] log x ∧ ∃ d ∈ D, Requires l d x

/-- No infinite chain of required conversions exists. If it did, some
original reference node would trigger infinitely many conversions. After
descending its tower the logarithmic test fails permanently. -/
theorem wellFounded_descendant [l.NeBot] (D : Finset (α → ℝ)) :
    WellFounded (Descendant l D) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨?_⟩
  rintro ⟨f, hf⟩
  have hg : ∀ n, Tendsto (f n) l atTop := fun n => (hf n).1
  have ho : ∀ n, f (n+1) =O[l] log (f n) := fun n => (hf n).2.1
  have hfreq : ∃ᶠ n : ℕ in atTop, ∃ d ∈ D, Requires l d (f n) :=
    (Eventually.of_forall (fun n => (hf n).2.2)).frequently
  obtain ⟨d, _, hd⟩ := (frequently_exists_finite D.finite_toSet).mp hfreq
  obtain ⟨n, hn⟩ := hd.exists
  obtain ⟨m, hm⟩ := descend_tower hg ho hn.1
  have hstep : ∀ n, log (f (n+1)) =o[l] log (f n) :=
    fun n => (log_littleO (hg (n+1))).trans_isBigO (ho n)
  have hsmall : ∀ k, m + 1 ≤ k → log (f k) =o[l] log d := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact (hstep m).trans_isBigO (log_bigO_of_le (hg m) hm)
    | succ k _ ih => exact (hstep k).trans ih
  obtain ⟨k, hk, hkd⟩ := frequently_atTop.mp hd (m+1)
  exact not_littleO_self (grows_log (hg k)) ((hsmall k hk).trans_isBigO hkd.2)

end Hilbert16.Flags
