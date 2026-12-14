module

public import Hilbert16.Interior.RootScale

@[expose] public section

/-!
# Resolving a root relative to a critical point or zero

Every nonzero polynomial of the given degree has a finite
candidate list of lower-degree centers. A root at its selected
center is already known. Every other root lies in one of a
fixed finite list of simple analytic charts after translation
and scaling. The normalized argument has norm one.
-/

noncomputable section
open Set Metric
namespace Hilbert16.Interior.Scalar

variable {m : ℕ} {a : Coeff m} {z c : ℂ}

theorem nonconstant (ha : a ≠ 0) (hz : poly a z = 0) : (algebraic a).derivative ≠ 0 := by
  intro h
  have hc := Polynomial.eq_C_of_derivative_eq_zero h
  have ht (t) : poly a t = (algebraic a).coeff 0 := by
    rw [← algebraic_eval]
    conv_lhs => rw [hc,Polynomial.eval_C]
  have he : poly a = 0 := funext fun t => (ht t).trans ((ht z).symm.trans hz)
  obtain ⟨j,_,hj⟩ := high ha z
  simp [he] at hj

def centers (a : Coeff m) := insert 0 (algebraic a).derivative.roots.toFinset

theorem centers_bound (a : Coeff m) : (centers a).card ≤ (m-1)+1 :=
  (Finset.card_insert_le ..).trans (Nat.add_le_add_right
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
      ((Polynomial.natDegree_derivative_le _).trans (Nat.sub_le_sub_right (algebraic_degree a) 1)))) _)

theorem choose_center (ha : a ≠ 0) (hz : poly a z = 0) :
    ∃ c ∈ centers a, ‖z-c‖ ≤ ‖z‖ ∧ ∀ w, deriv (poly a) w = 0 → ‖z-c‖ ≤ ‖z-w‖ := by
  have h : 0 ∈ centers a := Finset.mem_insert_self ..
  obtain ⟨c,hc,he⟩ := Finset.exists_min_image (centers a) (fun c => ‖z-c‖) ⟨0,h⟩
  refine ⟨c,hc,by simpa using he 0 h,fun w hw => he _ (Finset.mem_insert_of_mem ?_)⟩
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (nonconstant ha hz)).mpr
    ((algebraic_deriv _ _).trans hw))

def change (z c : ℂ) (s : ℝ) : ℂ := (z-c)/s

theorem change_eq (z c : ℂ) {s : ℝ} (hs : 0 < s) : c+s*change z c s = z := by
  have h : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [change,mul_div_cancel₀ _ h,add_sub_cancel]

theorem framed_root (ha : a ≠ 0) (hz : poly a z = 0)
    (he : ∀ w, deriv (poly a) w = 0 → ‖z-c‖ ≤ ‖z-w‖)
    {s H : ℝ} (hs : 0 < s) (hH : 0 < H) (hu : ‖z-c‖ ≤ H*s) (hl : s ≤ H*‖z-c‖) :
    let b := framed a c s
    let u := change z c s
    ‖b‖ = 1 ∧ ‖u‖ ≤ H ∧ poly b u = 0 ∧ ∀ w, deriv (poly b) w = 0 → H⁻¹ ≤ ‖u-w‖ := by
  have hn : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hn' := dilate_nonzero (shift_nonzero ha c) hn
  have hs' : ‖(s:ℂ)‖ = s := by simp [abs_of_pos hs]
  refine ⟨unit_norm hn',?_,?_,?_⟩
  · rw [change,norm_div,hs',div_le_iff₀ hs]
    exact hu
  · rw [framed_eq,change_eq _ _ hs,hz,mul_zero]
  intro w hw
  rw [framed_deriv] at hw
  have hd : deriv (poly a) (c+s*w) = 0 := by simpa [hn',hn] using hw
  have hi := he _ hd
  have ht : z-(c+s*w) = s*(change z c s-w) := by
    rw [mul_sub]
    linear_combination -(change_eq z c hs)
  rw [ht,norm_mul,hs'] at hi
  apply (inv_le_iff_one_le_mul₀' hH).mpr
  apply le_of_mul_le_mul_right _ hs
  calc
    1*s = s := one_mul _
    _ ≤ H*‖z-c‖ := hl
    _ ≤ H*(s*‖change z c s-w‖) := mul_le_mul_of_nonneg_left hi hH.le
    _ = _ := by ring

theorem root_clusters (m : ℕ) :
    ∃ δ > 0, ∃ S : Finset (RootPatch (fun z : Coeff m × ℂ => poly z.1 z.2) δ),
    ∀ (a : Coeff m) (z : ℂ), a ≠ 0 → poly a z = 0 →
      ∃ c ∈ centers a, ‖z-c‖ ≤ ‖z‖ ∧ (z = c ∨ ∃ i j : Fin (m+1),
        i < j ∧ (shift a c) i ≠ 0 ∧ (shift a c) j ≠ 0 ∧
        let s := rootScale (shift a c) i j
        0 < s ∧ ‖z-c‖ ≤ (m+1:ℕ)*s ∧ s ≤ (m+1:ℕ)*‖z-c‖ ∧ ∃ R ∈ S,
          (framed a c s,change z c s) ∈ R.inside ∧ z = c+s*R.root (framed a c s)) := by
  let H : ℝ := (m+1:ℕ)
  have hH : 1 ≤ H := by simp [H]
  obtain ⟨δ,hδ,S,hS⟩ := separated_patches m hH (inv_pos.mpr (zero_lt_one.trans_le hH))
  refine ⟨δ,hδ,S,fun a z ha hz => ?_⟩
  obtain ⟨c,hc,he,hc'⟩ := choose_center ha hz
  refine ⟨c,hc,he,?_⟩
  by_cases h : z = c
  · exact Or.inl h
  have ht : poly (shift a c) (z-c) = 0 := by simpa [poly_shift] using hz
  obtain ⟨i,j,hij,hi,hj,hs,hu,hl⟩ := comparable_scale (shift_nonzero ha c) (sub_ne_zero.mpr h) ht
  let s := rootScale (shift a c) i j
  obtain ⟨hn,hb,h₀,hr⟩ := framed_root ha hz hc' hs (zero_lt_one.trans_le hH) hu hl
  obtain ⟨R,hR,hx⟩ := hS _ _ hn hb h₀ hr
  refine Or.inr ⟨i,j,hij,hi,hj,hs,hu,hl,R,hR,hx,?_⟩
  have hg := (R.graph _ (ball_subset_closedBall (ball_subset_ball (half_le_self R.positive.le) hx))).mp h₀
  rw [hg,change_eq _ _ hs]

end Hilbert16.Interior.Scalar
