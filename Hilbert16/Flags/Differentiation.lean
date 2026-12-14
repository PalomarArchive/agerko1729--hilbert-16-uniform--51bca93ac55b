module

public import Hilbert16.Flags.Growth

@[expose] public section

/-!
# Rates of the paths

The derivative of a cap is a weighted combination of the two
logarithmic rates. For the tower the chain rule introduces the
product of its proper levels.
-/

open Filter Asymptotics Function
open scoped Topology Classical

noncomputable section

namespace Hilbert16.Flags

def towerValue (m : ℕ) (x : ℝ) := Real.exp^[m] (Real.exp x ^ 2)

def towerRate (m : ℕ) (x : ℝ) := 2 * ∏ k ∈ Finset.range m, towerValue k x

theorem towerValue_succ (m : ℕ) (x : ℝ) :
    towerValue (m+1) x = Real.exp (towerValue m x) := iterate_succ_apply' ..

theorem towerRate_succ (m : ℕ) (x : ℝ) :
    towerRate (m+1) x = towerRate m x * towerValue m x := by
  simp [towerRate, Finset.prod_range_succ, mul_assoc]

theorem towerValue_one_le (m : ℕ) {x : ℝ} (hx : 0 ≤ x) : 1 ≤ towerValue m x := by
  induction m with
  | zero => exact one_le_pow₀ (Real.one_le_exp_iff.mpr hx)
  | succ m ih => rw [towerValue_succ]; exact Real.one_le_exp_iff.mpr (zero_le_one.trans ih)

theorem towerRate_two_le (m : ℕ) {x : ℝ} (hx : 0 ≤ x) : 2 ≤ towerRate m x := by
  induction m with
  | zero => simp [towerRate]
  | succ m ih =>
    rw [towerRate_succ]
    exact ih.trans (le_mul_of_one_le_right (by linarith) (towerValue_one_le m hx))

theorem tower_deriv {F : ℝ → ℝ} {v u : ℝ} (hf : HasDerivAt F v u) (m : ℕ) :
    HasDerivAt (fun x => towerValue m (F x)) (towerValue m (F u) * towerRate m (F u) * v) u := by
  induction m with
  | zero =>
    have h := hf.exp.pow 2
    simp only [towerValue, iterate_zero, id_eq, towerRate, Finset.range_zero, Finset.prod_empty,
      mul_one]
    convert h using 1
    ring
  | succ m ih =>
    simp only [towerValue_succ, towerRate_succ]
    convert ih.exp using 1
    ring

def capRate (x y d : ℝ) := (y + x*d)/(x+y)

theorem capRate_bounds {x y d : ℝ} (hx : 0 < x) (hy : 0 < y) (hd : 1 ≤ d) :
    1 ≤ capRate x y d ∧ capRate x y d ≤ d := by
  unfold capRate
  rw [le_div_iff₀ (add_pos hx hy), div_le_iff₀ (add_pos hx hy)]
  constructor <;> nlinarith

theorem harmonic_deriv {X Y : ℝ → ℝ} {v u : ℝ}
    (hx : HasDerivAt X (X u) u) (hy : HasDerivAt Y (Y u * v) u)
    (h : X u + Y u ≠ 0) :
    HasDerivAt (fun x => harmonic (X x) (Y x)) (harmonic (X u) (Y u) * capRate (X u) (Y u) v) u := by
  convert (hx.mul hy).div (hx.add hy) h using 1 <;> try rfl
  simp only [harmonic, capRate, Pi.add_apply, Pi.mul_apply]
  field_simp
  ring

namespace Layout.Ray

variable {α β : Type*} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n} {g : Filter β}
  (R : L.Ray g) {i j k : Fin (n+1)} {a : β}

def realFn (i : Fin (n+1)) (a : β) : ℝ → ℝ := L.realPath (R.anchor a) (R.test a) i

def bgFn (i : Fin (n+1)) (a : β) (u : ℝ) := (R.test a i u).re

def D (i : Fin (n+1)) (a : β) := deriv (R.realFn i a) (R.height a)

def bgD (i : Fin (n+1)) (a : β) := deriv (R.bgFn i a) (R.height a)

def W (i : Fin (n+1)) := R.Z i * R.D i

def gapD (i : Fin (n+1)) := R.D i - R.D (prev i)

def towerD (j : Fin (n+1)) (a : β) :=
  towerRate (L.depth j - 1) (R.F (L.root j) a) * R.D (L.root j) a

def rateRule (i : Fin (n+1)) (a : β) :=
  if L.dep i then (∑ j, L.coeff i j * R.W j a) + R.bgD i a
  else if i = 0 then R.X i a
  else if L.dep (prev i) then 2 * R.T (prev i) a ^ 2 * R.towerD (prev i) a + R.X i a
  else if L.capped i then
    R.D (prev i) a + R.G i a * capRate (R.X i a) (R.Y i a) (R.D (L.cap i) a)
  else R.D (prev i) a + R.X i a

/-- Only real background differentiability near the sample is
required for the real first-order formulas. -/
theorem hasDerivAt_path (ha : L.Ready (R.anchor a))
    (hb : ∀ᶠ x : ℝ in 𝓝 (R.height a), ∀ i, L.dep i → (R.test a i x).im = 0)
    (hd : ∀ i, L.dep i → DifferentiableAt ℝ (R.bgFn i a) (R.height a)) (i : Fin (n+1)) :
    HasDerivAt (R.realFn i a) (R.rateRule i a) (R.height a) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hprev : ∀ j < i, HasDerivAt (R.realFn j a) (R.D j a) (R.height a) :=
      fun j hj => (ih j hj).differentiableAt.hasDerivAt
    have heq : R.realFn i a =ᶠ[𝓝 (R.height a)] fun x =>
        L.realRule (R.anchor a) i (R.bgFn i a x) x (fun j => R.realFn j a x) :=
      hb.mono fun x hx => L.realPath_rule x hx i
    have hx : HasDerivAt (fun x => L.slow i (R.anchor a) * Real.exp x) (R.X i a) (R.height a) :=
      (Real.hasDerivAt_exp _).const_mul _
    refine HasDerivAt.congr_of_eventuallyEq ?_ heq
    unfold rateRule realRule
    split_ifs with hdep h0 hp hc
    · refine (HasDerivAt.fun_sum (u := Finset.univ) fun j _ => ?_).add (hd i hdep).hasDerivAt
      by_cases hz : L.coeff i j = 0
      · simpa [hz] using (hasDerivAt_const (R.height a) (0 : ℝ))
      · exact (hprev j ((L.coeff_le_child hz).trans_lt (L.child_lt hdep))).exp.const_mul _
    · exact hx
    · have hr := hprev _ ((L.root_le _).trans_lt (prev_lt h0))
      have ht := ((tower_deriv hr (L.depth (prev i)-1)).pow 2).add hx
      convert ht using 1 <;> try rfl
      change _ = 2 * R.T (prev i) a ^ 1 * (R.T (prev i) a * _ * _) + _
      unfold towerD
      change _ = 2 * R.T (prev i) a ^ 1 * (R.T (prev i) a *
        towerRate (L.depth (prev i)-1) (R.F (L.root (prev i)) a) * R.D _ a) + R.X i a
      ring
    · let y := fun x => L.eta i (R.anchor a) * Real.exp (R.realFn (L.cap i) a x)
      have hy : HasDerivAt y (y (R.height a) * R.D (L.cap i) a) (R.height a) := by
        rw [show y (R.height a) * _ = L.eta i (R.anchor a) *
          (Real.exp (R.realFn (L.cap i) a (R.height a)) * R.D (L.cap i) a) from mul_assoc ..]
        exact (hprev _ (L.cap_spec hc).1).exp.const_mul _
      have hden : R.X i a + R.Y i a ≠ 0 :=
        (add_pos (mul_pos (ha.slow _ hdep) (Real.exp_pos _)) (R.Y_positive _ _)).ne'
      rw [R.eq_cap hc]
      exact (hprev _ (prev_lt h0)).add (harmonic_deriv hx hy hden)
    · exact (hprev _ (prev_lt h0)).add hx

structure Smooth (R : L.Ray g) : Prop where
  real : ∀ᶠ a in g, ∀ᶠ x : ℝ in 𝓝 (R.height a), ∀ i, L.dep i → (R.test a i x).im = 0
  diff : ∀ᶠ a in g, ∀ i, L.dep i → DifferentiableAt ℝ (R.bgFn i a) (R.height a)
  bounded : ∀ i, L.dep i → R.bgD i =O[g] (fun _ => (1 : ℝ))

theorem Smooth.eq_rule [l.NeBot] {R : L.Ray g} (h : R.Smooth) (i : Fin (n+1)) :
    R.D i =ᶠ[g] R.rateRule i := by
  filter_upwards [R.far.anchors.mono fun _ h => h.1, h.real, h.diff] with a ha hb hd
  exact (R.hasDerivAt_path ha hb hd i).deriv

end Layout.Ray
end Hilbert16.Flags
