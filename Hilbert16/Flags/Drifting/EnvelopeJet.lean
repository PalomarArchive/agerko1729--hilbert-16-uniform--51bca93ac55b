module

public import Hilbert16.Flags.Drifting.Cap
public import Hilbert16.Flags.HoloJets
public import Hilbert16.Flags.Correction

@[expose] public section

/-! A common polynomial envelope for finitely many path
expressions and their first-order defects. -/

noncomputable section
open Filter Function Set Topology Complex Metric
namespace Hilbert16.Flags
open CauchyGreen

private lemma correction_disc {z : ℂ} {q : ℝ} (hz : 2 ≤ z.re) (hq : 0 ≤ q) (k : ℕ) :
    ‖iteratedDeriv k (correction q) z‖ ≤ (k.factorial:ℝ)*(Real.exp 1 * ‖Complex.exp z‖) := by
  have hr (w : ℂ) (hw : w ∈ closedBall z 1) : 1 ≤ w.re ∧ w.re ≤ 1+z.re := by
    rw [mem_closedBall,dist_eq_norm] at hw
    have ht := abs_le.mp ((abs_re_le_norm (w-z)).trans hw)
    simp only [sub_re] at ht
    constructor <;> linarith
  have ha : DifferentiableOn ℂ (correction q) (closedBall z 1) :=
    fun w hw => (correction_analytic (by linarith [(hr w hw).1]) q).differentiableAt.differentiableWithinAt
  have hb (w : ℂ) (hw : w ∈ sphere z 1) : ‖correction q w‖ ≤ Real.exp 1 * ‖Complex.exp z‖ := by
    obtain ⟨hl,hu⟩ := hr w (sphere_subset_closedBall hw)
    have he := hl.trans (re_le_norm w)
    rw [norm_correction q (lt_of_lt_of_le zero_lt_one he)]
    refine (div_le_self (norm_nonneg _) (Real.one_le_rpow he hq)).trans ?_
    rw [norm_exp,norm_exp,← Real.exp_add]
    exact Real.exp_le_exp.mpr hu
  simpa only [one_pow,div_one] using norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k one_pos
    (ha.diffContOnCl_ball Subset.rfl) hb

variable {β ι : Type*} {m : Filter β}

structure JetCover (m : Filter β) where
  T : β → ℝ
  grows : Tendsto T m atTop
  δ : β → ℝ
  nonneg : ∀ x,0 ≤ δ x
  point : β → ℂ

namespace JetCover
variable (C : JetCover m) {f g : β → ℂ → ℂ}

def Has (f : β → ℂ → ℂ) : Prop := ∃ k,∀ᶠ x in m,JetCap (C.T x) (C.δ x) (C.point x) k (f x)

variable {C}

lemma Has.add (hf : C.Has f) (hg : C.Has g) : C.Has (fun x z => f x z+g x z) := by
  obtain ⟨k,hf⟩ := hf
  obtain ⟨l,hg⟩ := hg
  refine ⟨max k l+1,?_⟩
  filter_upwards [C.grows.eventually_ge_atTop 2,hf,hg] with x ht hf hg
  exact hf.add ht (C.nonneg _) hg

lemma Has.scale (hf : C.Has f) (c : ℂ) : C.Has (fun x z => c*f x z) := by
  obtain ⟨k,hf⟩ := hf
  refine ⟨1+k+k+1+k,?_⟩
  filter_upwards [C.grows.eventually_ge_atTop 2,hf,C.grows.eventually_ge_atTop ‖c‖] with x ht hf hg
  exact hf.scale ht c hg

lemma Has.sub (hf : C.Has f) (hg : C.Has g) : C.Has (fun x z => f x z-g x z) := by
  simpa only [neg_one_mul,← sub_eq_add_neg] using hf.add (hg.scale (-1))

lemma Has.sum {F : ι → β → ℂ → ℂ} {s : Finset ι} (h : ∀ j ∈ s,C.Has (F j)) :
    C.Has (fun x z => ∑ j ∈ s,F j x z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨0,(C.grows.eventually_ge_atTop 2).mono fun x hx => JetCap.zero hx (C.nonneg _)⟩
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self ..)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

lemma Has.exp (hf : C.Has f) (he : ∀ᶠ x in m,‖Complex.exp (f x (C.point x))‖ ≤ C.T x^2) :
    C.Has (fun x z => Complex.exp (f x z)) := by
  obtain ⟨k,hf⟩ := hf
  refine ⟨2+k+1+k,?_⟩
  filter_upwards [C.grows.eventually_ge_atTop 2,hf,he] with x ht hf hg
  exact hf.exp ht hg

lemma Has.correct {q : ℝ} (hf : C.Has f) (hq : 0 ≤ q)
    (he : ∀ᶠ x in m,‖Complex.exp (f x (C.point x))‖ ≤ C.T x^2)
    (hh : ∀ᶠ x in m,2 ≤ (f x (C.point x)).re) :
    C.Has (fun x z => correction q (f x z)) := by
  obtain ⟨k,hf⟩ := hf
  refine ⟨3+k+1+k,?_⟩
  filter_upwards [C.grows.eventually_ge_atTop (2*Real.exp 1),C.grows.eventually_ge_atTop 2,hf,he,hh] with x hm ht hf he hh
  let z := f x (C.point x)
  have hp (n : ℕ) (hn : (n.factorial:ℝ) ≤ 2) : ‖iteratedDeriv n (correction q) z‖ ≤ C.T x^3 := calc
    _ ≤ _ := correction_disc hh hq n
    _ ≤ 2*(Real.exp 1*C.T x^2) := by gcongr
    _ = (2*Real.exp 1)*C.T x^2 := by ring
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg (C.T x))]
  refine hf.compose (g := correction q) (f := f x) ht (correction_analytic (by linarith) q) ?_ ?_ ?_
  · simpa only [iteratedDeriv_zero] using hp 0 (by norm_num)
  · simpa only [iteratedDeriv_one] using hp 1 (by norm_num)
  simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using hp 2 (by norm_num)
end JetCover
end Hilbert16.Flags
