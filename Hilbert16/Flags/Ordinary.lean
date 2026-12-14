module

public import Hilbert16.Flags.Domain
public import Hilbert16.Flags.RealJets

@[expose] public section

/-!
# Ordinary paths and the affine background tests

In anchored coordinates the ordinary displacement from its center
is multiplied by a decaying exponential. Affine evaluation commutes
with this interpolation, so the same formula applies to every flag
background. The bounds include arbitrarily small positive decay rates.
-/

open Filter Function Set Complex
open scoped Topology ComplexConjugate

noncomputable section

namespace Hilbert16.Flags

def relax (c x δ : ℝ) (s : ℂ) := (c : ℂ) + (x-c) * Complex.exp (-δ*s)

@[simp] theorem relax_anchor (c x δ : ℝ) : relax c x δ 0 = x := by simp [relax]

theorem relax_analytic (c x δ : ℝ) (s : ℂ) : AnalyticAt ℂ (relax c x δ) s :=
  analyticAt_const.add (analyticAt_const.mul (analyticAt_const.mul analyticAt_id).cexp)

theorem relax_conj (c x δ : ℝ) (s : ℂ) : relax c x δ (conj s) = conj (relax c x δ s) := by
  simp [relax,← exp_conj]

theorem relax_real (c x δ u : ℝ) : relax c x δ u = (↑(c + (x-c)*Real.exp (-δ*u)) : ℂ) := by
  simp [relax]

theorem relax_return (c x : ℝ) {δ : ℝ} (hd : 0 < δ) :
    Tendsto (fun u : ℝ => relax c x δ u) atTop (𝓝 c) := by
  have hh := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (tendsto_id.const_mul_atTop hd))).const_mul (x-c)
  have he := continuous_ofReal.continuousAt.tendsto.comp (hh.const_add c)
  simpa only [comp_def,id_eq,relax_real,neg_mul,mul_zero,add_zero] using he

theorem relax_size (c x δ : ℝ) (s : ℂ) :
    ‖relax c x δ s - c‖ = |x-c| * Real.exp (-δ*s.re) := by
  simp [relax,Complex.norm_exp,← ofReal_sub]

theorem relax_bound (c x : ℝ) {D B δ : ℝ} (hd : δ ∈ Icc 0 D) {s : ℂ} (hs : -B ≤ s.re) :
    ‖relax c x δ s - c‖ ≤ |x-c| * Real.exp (D*|B|) := by
  rw [relax_size]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ δ * |B| := by
      have hh : -s.re ≤ |B| := (by linarith : -s.re ≤ B).trans (le_abs_self B)
      linarith only [mul_le_mul_of_nonneg_left hh hd.1]
    _ ≤ _ := mul_le_mul_of_nonneg_right hd.2 (abs_nonneg _)

theorem relax_deriv (c x δ : ℝ) (s : ℂ) :
    HasDerivAt (relax c x δ) (-(δ:ℂ)*(relax c x δ s-c)) s := by
  have h := (((((hasDerivAt_id s).const_mul (-(δ:ℂ))).cexp).const_mul
    ((x:ℂ)-c)).const_add (c:ℂ))
  convert h using 1
  · rfl
  simp only [relax,id_eq,mul_one]
  ring

theorem relax_jet (c x δ : ℝ) (k : ℕ) (s : ℂ) :
    iteratedDeriv (k+1) (relax c x δ) s = (-(δ:ℂ))^(k+1) * (relax c x δ s - c) := by
  induction k generalizing s with
  | zero => simpa using (relax_deriv c x δ s).deriv
  | succ k ih =>
    rw [iteratedDeriv_succ,funext ih]
    have hd := (((relax_deriv c x δ s).sub_const (c:ℂ)).const_mul ((-(δ:ℂ))^(k+1))).deriv
    rw [hd,pow_succ]
    ring

theorem relax_jet_bound (c x : ℝ) {D B δ : ℝ} (hd : δ ∈ Icc 0 D) {s : ℂ} (hs : -B ≤ s.re)
    (k : ℕ) :
    ‖iteratedDeriv (k+1) (relax c x δ) s‖ ≤ δ * D^k * |x-c| * Real.exp (D*|B|) := by
  rw [relax_jet,norm_mul,norm_pow,norm_neg,norm_real,Real.norm_of_nonneg hd.1,pow_succ']
  have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.1 hd.2 k) hd.1
  exact (mul_le_mul hp (relax_bound c x hd hs) (norm_nonneg _)
    (mul_nonneg hd.1 (pow_nonneg (hd.1.trans hd.2) _))).trans_eq (by ring)

theorem relax_affine {ι : Type*} (s : Finset ι) (c x a : ι → ℝ) (b δ : ℝ) (z : ℂ) :
    relax (b + ∑ j ∈ s, a j * c j) (b + ∑ j ∈ s, a j * x j) δ z =
      b + ∑ j ∈ s, (a j : ℂ) * relax (c j) (x j) δ z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [relax]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [add_left_comm (b:ℂ),← ih]
    simp only [relax,ofReal_add,ofReal_mul]
    ring

namespace Layout

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)

def center (i : Fin (n+1)) := (L.background_converges i).choose

theorem tends_center (i : Fin (n+1)) : Tendsto (L.background i) l (𝓝 (L.center i)) :=
  (L.background_converges i).choose_spec

def ordinary (a : α) (δ : ℝ) (i : Fin (n+1)) := relax (L.center i) (L.background i a) δ

theorem ordinary_anchor [l.NeBot] :
    ∀ᶠ a in l, ∀ δ i, L.path a (L.ordinary a δ) i 0 = L.anchorLog i a :=
  L.eventually_ready.mono fun _ ha _ i => L.path_anchor ha (fun _ _ => relax_anchor ..) i

theorem ordinary_holo (B D : ℝ) :
    ∃ M : ℝ, ∀ᶠ a in l, ∀ δ ∈ Icc 0 D, L.Holo B M (L.ordinary a δ) := by
  let E := Real.exp (D*|B+1|)
  let C := ∑ i, |L.center i|
  have hc : ∀ i, |L.center i| ≤ C :=
    fun i => Finset.single_le_sum (fun j _ => abs_nonneg (L.center j)) (Finset.mem_univ i)
  have hb : ∀ᶠ a in l, ∀ i, |L.background i a - L.center i| ≤ 1 := by
    refine eventually_all.mpr fun i => ?_
    have hh := (L.tends_center i).sub_const (L.center i)
    rw [sub_self] at hh
    exact (hh.eventually (Icc_mem_nhds neg_one_lt_zero one_pos)).mono fun _ h => abs_le.mpr h
  have he : 0 ≤ E := (Real.exp_pos _).le
  refine ⟨max (C+E) (D*E),?_⟩
  filter_upwards [hb] with a hb δ hd
  have hh : ∀ z ∈ window B, ∀ i, ‖L.ordinary a δ i z - L.center i‖ ≤ E := by
    intro z hz i
    have hu : -(B+1) ≤ z.re := by linarith [hz.1]
    exact (relax_bound _ _ hd hu).trans (mul_le_of_le_one_left he (hb i))
  refine ⟨fun _ _ _ _ => relax_analytic ..,fun _ _ _ _ => relax_conj ..,?_,?_⟩
  · intro z hz i _
    have hl := (norm_sub_norm_le _ _).trans (hh z hz i)
    rw [norm_real,Real.norm_eq_abs] at hl
    exact le_trans (by linarith [hc i]) (le_max_left ..)
  intro z hz i _
  have h := hh z hz i
  rw [ordinary,(relax_deriv ..).deriv,norm_mul,norm_neg,norm_real,Real.norm_of_nonneg hd.1]
  exact (mul_le_mul hd.2 h (norm_nonneg _) (hd.1.trans hd.2)).trans (le_max_right ..)

end Layout
end Hilbert16.Flags
