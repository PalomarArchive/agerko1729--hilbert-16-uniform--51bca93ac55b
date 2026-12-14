module

public import Hilbert16.Flags.Structure
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# Paths through the anchors

We translate the path variable by the real anchor height. In these
coordinates the anchor lies at zero, the common slow factor is
`exp s`, and the smallest logarithm is `anchorLog 0 * exp s`.
None of the defining formulas depends on a backstep.
-/

open Filter Asymptotics Function
open scoped Topology Classical

noncomputable section

namespace Hilbert16.Flags.Layout

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) {i j k : Fin (n+1)}

def eta (i : Fin (n+1)) (a : α) : ℝ :=
  max (Real.sqrt (L.gap i a / L.scale (L.cap i) a)) (Real.exp (-Real.sqrt (L.anchorLog 0 a)))

def anchorCap (i : Fin (n+1)) (a : α) : ℝ := L.eta i a * L.scale (L.cap i) a

theorem eta_pos (i : Fin (n+1)) (a : α) : 0 < L.eta i a :=
  (Real.exp_pos _).trans_le (le_max_right ..)

theorem eta_tends_zero (hi : L.capped i) : Tendsto (L.eta i) l (𝓝 0) := by
  have hs := (L.cap_small hi).tendsto_div_nhds_zero.sqrt
  have he := Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (Real.tendsto_sqrt_atTop.comp (L.grows_anchorLog 0)))
  have hh := hs.max he
  rw [Real.sqrt_zero, max_self] at hh
  exact hh

theorem gap_negligible (hi : L.capped i) : L.gap i =o[l] L.anchorCap i := by
  have hp := prev_lt ((Fin.zero_le _).trans_lt (L.cap_spec hi).1).ne'
  refine isLittleO_iff.mpr fun c hc => ?_
  filter_upwards [(L.grows_gap hp).eventually_gt_atTop 0,
    (L.grows (L.cap i)).eventually_gt_atTop 0,
    (L.eta_tends_zero hi).eventually (gt_mem_nhds hc)] with a hg hz he
  let g := L.gap i a
  let z := L.scale (L.cap i) a
  let e := L.eta i a
  change 0 < g at hg
  change ‖g‖ ≤ c * ‖e*z‖
  rw [Real.norm_of_nonneg hg.le, Real.norm_of_nonneg (mul_pos (L.eta_pos i a) hz).le]
  have he' : Real.sqrt (g / z) ≤ e := le_max_left ..
  have h := (Real.sq_sqrt (div_pos hg hz).le).symm.trans_le
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) he' 2)
  have := (div_le_iff₀ hz).mp h
  calc
    g ≤ e^2*z := this
    _ = e*(e*z) := by ring
    _ ≤ c*(e*z) := mul_le_mul_of_nonneg_right he.le (mul_pos (L.eta_pos i a) hz).le

theorem gap_lt_cap (hi : L.capped i) : ∀ᶠ a in l, L.gap i a < L.anchorCap i a := by
  filter_upwards [(L.gap_negligible hi).bound (by norm_num : (0 : ℝ) < 1/2),
    (L.grows (L.cap i)).eventually_gt_atTop 0] with a ha hz
  have hp : 0 < L.anchorCap i a := mul_pos (L.eta_pos _ _) hz
  rw [Real.norm_of_nonneg hp.le, Real.norm_eq_abs] at ha
  linarith [le_abs_self (L.gap i a)]

def slow (i : Fin (n+1)) (a : α) : ℝ :=
  if i = 0 then L.anchorLog 0 a
  else if L.dep (prev i) then L.anchorLog i a - L.tower (prev i) a ^ 2
  else if L.capped i then L.gap i a * L.anchorCap i a / (L.anchorCap i a - L.gap i a)
  else L.gap i a

theorem slow_grows [l.NeBot] (hi : ¬ L.dep i) : Tendsto (L.slow i) l atTop := by
  by_cases h0 : i = 0
  · subst i; exact L.grows_anchorLog 0
  have hg := L.grows_gap (prev_lt h0)
  by_cases hp : L.dep (prev i)
  · have h := (L.tower_small hi hp (prev_lt h0)).bound (by norm_num : (0 : ℝ) < 1/2)
    refine tendsto_atTop_mono' l ?_ ((L.grows_anchorLog i).atTop_div_const (by norm_num : (0 : ℝ)<2))
    filter_upwards [h, (L.grows_anchorLog i).eventually_gt_atTop 0] with a ha ha'
    rw [Real.norm_of_nonneg ha'.le, Real.norm_of_nonneg (sq_nonneg _)] at ha
    simp only [slow, h0, hp, ↓reduceIte]
    linarith
  by_cases hc : L.capped i
  · refine tendsto_atTop_mono' l ?_ hg
    filter_upwards [L.gap_lt_cap hc] with a ha
    simp only [slow, h0, hp, hc, ↓reduceIte]
    change L.gap i a ≤ _
    rw [le_div_iff₀ (sub_pos.mpr ha)]
    nlinarith [sq_nonneg (L.gap i a)]
  · unfold slow; simp only [h0, hp, hc, ↓reduceIte]; exact hg

/-- The one-step rules of Construction 4.15. -/
def rule (a : α) (i : Fin (n+1)) (b s : ℂ) (F : Fin (n+1) → ℂ) : ℂ :=
  let x := L.slow i a * Complex.exp s
  if L.dep i then (∑ j, L.coeff i j * Complex.exp (F j)) + b
  else if i = 0 then x
  else if L.dep (prev i) then
    (Complex.exp^[L.depth (prev i)-1] (Complex.exp (F (L.root (prev i))) ^ 2)) ^ 2 + x
  else if L.capped i then
    let y := L.eta i a * Complex.exp (F (L.cap i))
    F (prev i) + x*y/(x+y)
  else F (prev i) + x

theorem rule_congr {a : α} {b b' s : ℂ} {F G : Fin (n+1) → ℂ} (hb : L.dep i → b = b')
    (h : ∀ j < i, (L.dep j → L.dep i) → F j = G j) :
    L.rule a i b s F = L.rule a i b' s G := by
  unfold rule
  split_ifs with hd h0 hp hc
  · rw [hb hd]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hz : L.coeff i j = 0
    · simp [hz]
    · rw [h j ((L.coeff_le_child hz).trans_lt (L.child_lt hd)) (fun _ => hd)]
  · rfl
  · rw [h _ ((L.root_le _).trans_lt (prev_lt h0)) (fun he => ((L.chain _).endpoints.1 he).elim)]
  · rw [h _ (prev_lt h0) (fun he => (hp he).elim),
      h _ (L.cap_spec hc).1 (fun he => ((L.cap_spec hc).2.2.2 he).elim)]
  · rw [h _ (prev_lt h0) (fun he => (hp he).elim)]

/-- The prescribed complex logarithm along a path. -/
def path (a : α) (b : Fin (n+1) → ℂ → ℂ) (i : Fin (n+1)) (s : ℂ) : ℂ :=
  L.rule a i (b i s) s (fun j => if j < i then path a b j s else 0)
termination_by i.val

theorem path_rule (a : α) (b : Fin (n+1) → ℂ → ℂ) (i : Fin (n+1)) (s : ℂ) :
    L.path a b i s = L.rule a i (b i s) s (fun j => L.path a b j s) := by
  rw [path]
  exact L.rule_congr (fun _ => rfl) (fun _ h _ => ite_eq_left h)

/-- The free paths are independent of the background test. -/
theorem free_path_independent (a : α) (b b' : Fin (n+1) → ℂ → ℂ) (s : ℂ) (hi : ¬ L.dep i) :
    L.path a b i s = L.path a b' i s := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rw [L.path_rule a b, L.path_rule a b']
    exact L.rule_congr (fun h => (hi h).elim) fun j hj h => ih j hj (mt h hi)

def realRule (a : α) (i : Fin (n+1)) (b s : ℝ) (F : Fin (n+1) → ℝ) : ℝ :=
  let x := L.slow i a * Real.exp s
  if L.dep i then (∑ j, L.coeff i j * Real.exp (F j)) + b
  else if i = 0 then x
  else if L.dep (prev i) then
    (Real.exp^[L.depth (prev i)-1] (Real.exp (F (L.root (prev i))) ^ 2)) ^ 2 + x
  else if L.capped i then
    let y := L.eta i a * Real.exp (F (L.cap i))
    F (prev i) + x*y/(x+y)
  else F (prev i) + x

theorem cast_exp_iterate (m : ℕ) (x : ℝ) :
    (Real.exp^[m] x : ℂ) = Complex.exp^[m] (x : ℂ) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [iterate_succ_apply', iterate_succ_apply', Complex.ofReal_exp, ih]

theorem cast_rule (a : α) (i : Fin (n+1)) (b s : ℝ) (F : Fin (n+1) → ℝ) :
    (L.realRule a i b s F : ℂ) = L.rule a i b s (fun j => ↑(F j)) := by
  unfold realRule rule
  split_ifs <;> push_cast <;> try rfl
  rw [cast_exp_iterate]
  push_cast
  rfl

variable {a : α} {b : Fin (n+1) → ℂ → ℂ}

structure Ready (L : Layout f l n) (a : α) : Prop where
  positive : ∀ i, 0 < L.scale i a
  slow : ∀ i, ¬ L.dep i → 0 < L.slow i a
  caps : ∀ i, L.capped i → L.gap i a < L.anchorCap i a

theorem eventually_ready [l.NeBot] : ∀ᶠ a in l, L.Ready a := by
  have hs : ∀ᶠ a in l, ∀ i, ¬ L.dep i → 0 < L.slow i a := eventually_all.mpr fun i => by
    by_cases hi : L.dep i
    · exact Eventually.of_forall fun _ h => (h hi).elim
    · exact ((L.slow_grows hi).eventually_gt_atTop 0).mono fun _ h _ => h
  have hc : ∀ᶠ a in l, ∀ i, L.capped i → L.gap i a < L.anchorCap i a :=
    eventually_all.mpr fun i => by
      by_cases hi : L.capped i
      · exact (L.gap_lt_cap hi).mono fun _ h _ => h
      · exact Eventually.of_forall fun _ h => (hi h).elim
  filter_upwards [eventually_all.mpr (fun i => (L.grows i).eventually_gt_atTop 0), hs, hc]
    with a ha hs hc
  exact ⟨ha, hs, hc⟩

private theorem cap_recovery {x y : ℝ} (hy : 0 < y) (h : x < y) :
    (x*y/(y-x))*y / (x*y/(y-x) + y) = x := by
  have hd : y-x ≠ 0 := (sub_pos.mpr h).ne'
  have he : x*y/(y-x) + y = y^2/(y-x) := by field_simp; ring
  rw [he]
  field_simp

theorem realRule_anchor (ha : L.Ready a) (i : Fin (n+1)) :
    L.realRule a i (L.background i a) 0 (fun j => L.anchorLog j a) = L.anchorLog i a := by
  have he : ∀ j, Real.exp (L.anchorLog j a) = L.scale j a := fun j => Real.exp_log (ha.positive j)
  simp only [realRule, he, Real.exp_zero, mul_one]
  split_ifs with hd h0 hp hc
  · simpa [Finset.sum_apply] using (congrFun (L.relation hd) a).symm
  · subst i; rfl
  · change L.tower (prev i) a ^ 2 + L.slow i a = _
    simp [slow, h0, hp]
  · change _ + L.slow i a * L.anchorCap i a / (L.slow i a + L.anchorCap i a) = _
    simp only [slow, h0, hp, hc, ↓reduceIte]
    have hy : 0 < L.anchorCap i a := mul_pos (L.eta_pos _ _) (ha.positive _)
    rw [cap_recovery hy (ha.caps i hc)]
    simp [gap]
  · simp [slow, h0, hp, hc, gap]

/-- Every logarithm takes its original anchor value if the test
interpolates the ordinary backgrounds there. -/
theorem path_anchor (ha : L.Ready a) (hb : ∀ i, L.dep i → b i 0 = L.background i a)
    (i : Fin (n+1)) : L.path a b i 0 = L.anchorLog i a := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have he := L.cast_rule a i (L.background i a) 0 (fun j => L.anchorLog j a)
    rw [L.realRule_anchor ha, Complex.ofReal_zero] at he
    rw [L.path_rule, he]
    exact L.rule_congr (hb i) (fun j hj _ => ih j hj)

def realPath (a : α) (b : Fin (n+1) → ℂ → ℂ) (i : Fin (n+1)) (u : ℝ) : ℝ :=
  (L.path a b i u).re

/-- Real tests give real paths. -/
theorem path_real (u : ℝ) (hb : ∀ i, L.dep i → (b i u).im = 0) (i : Fin (n+1)) :
    L.path a b i u = (L.realPath a b i u : ℂ) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    let F := fun j => L.realPath a b j u
    have he : L.path a b i u = (L.realRule a i (b i u).re u F : ℂ) := by
      rw [L.path_rule, L.cast_rule]
      exact L.rule_congr (fun h => Complex.ext rfl (hb i h)) (fun j hj _ => ih j hj)
    unfold realPath
    rw [he, Complex.ofReal_re]

theorem realPath_rule (u : ℝ) (hb : ∀ i, L.dep i → (b i u).im = 0) (i : Fin (n+1)) :
    L.realPath a b i u = L.realRule a i (b i u).re u (fun j => L.realPath a b j u) := by
  apply Complex.ofReal_injective
  rw [← L.path_real u hb, L.path_rule, L.cast_rule]
  exact L.rule_congr (fun h => Complex.ext rfl (hb i h)) (fun j _ _ => L.path_real u hb j)

def denominator (a : α) (b : Fin (n+1) → ℂ → ℂ) (i : Fin (n+1)) (s : ℂ) : ℂ :=
  L.slow i a * Complex.exp s + L.eta i a * Complex.exp (L.path a b (L.cap i) s)

theorem analyticAt_iterate_cexp (m : ℕ) (s : ℂ) : AnalyticAt ℂ (Complex.exp^[m]) s := by
  induction m with
  | zero => exact analyticAt_id
  | succ m ih => rw [iterate_succ']; exact ih.cexp

/-- The caps are the only possible poles in the recursive
holomorphic path. Only smaller scales are needed. -/
theorem path_analytic {s : ℂ} {p : Fin (n+1)} (hb : ∀ j ≤ p, L.dep j → AnalyticAt ℂ (b j) s)
    (hc : ∀ j ≤ p, L.capped j → L.denominator a b j s ≠ 0) :
    ∀ i ≤ p, AnalyticAt ℂ (L.path a b i) s := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro hip
    have hprev : ∀ j < i, AnalyticAt ℂ (L.path a b j) s := fun j h => ih j h (h.le.trans hip)
    have hs : AnalyticAt ℂ (fun t => (L.slow i a : ℂ) * Complex.exp t) s :=
      analyticAt_const.mul analyticAt_cexp
    rw [show L.path a b i = fun t => L.rule a i (b i t) t (fun j => L.path a b j t)
      from funext (L.path_rule a b i)]
    unfold rule
    split_ifs with hd h0 hp hcap
    · refine (Finset.analyticAt_fun_sum _ fun j _ => ?_).add (hb i hip hd)
      by_cases hz : L.coeff i j = 0
      · simp [hz, analyticAt_const]
      · exact analyticAt_const.mul (hprev j ((L.coeff_le_child hz).trans_lt (L.child_lt hd))).cexp'
    · exact hs
    · have hk := hprev _ ((L.root_le _).trans_lt (prev_lt h0))
      exact (((analyticAt_iterate_cexp _ _).comp (hk.cexp'.pow 2)).pow 2).add hs
    · have hy : AnalyticAt ℂ (fun t => (L.eta i a : ℂ) * Complex.exp (L.path a b (L.cap i) t)) s :=
        analyticAt_const.mul (hprev _ (L.cap_spec hcap).1).cexp'
      exact (hprev _ (prev_lt h0)).add ((hs.mul hy).div (hs.add hy) (hc i hip hcap))
    · exact (hprev _ (prev_lt h0)).add hs

theorem path_analytic_real (ha : L.Ready a) (u : ℝ) (hb : ∀ i, L.dep i → (b i u).im = 0)
    (hb' : ∀ i, L.dep i → AnalyticAt ℂ (b i) u) (i : Fin (n+1)) :
    AnalyticAt ℂ (L.path a b i) u := by
  refine L.path_analytic (fun j _ => hb' j) ?_ _ le_rfl
  intro j _ hj
  rw [denominator, L.path_real u hb]
  have hslow := ha.slow _ (L.cap_spec hj).2.1
  have heta := L.eta_pos j a
  norm_cast
  positivity

end Hilbert16.Flags.Layout
