module

public import Hilbert16.Flags.Parity
public import Hilbert16.Flags.TaylorSegment

@[expose] public section

/-! Uniform error of the vertical polynomial inside a strip. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.TrialSegment
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (H : ℕ → ℝ × X → E)

theorem strip_bound (N : ℕ) (x : X) {r C : ℝ}
    (hs : ∀ j < N,∀ t,|t| ≤ r → HasDerivAt (fun u => H j (u,x)) (H (j+1) (t,x)) t)
    (hd : ∀ t,|t| ≤ r → ‖H N (t,x)‖ ≤ C) (v : ℝ) (hv : |v| ≤ r) :
    ‖H 0 (v,x) - poly H N (v,x)‖ ≤ C*r^N := by
  induction N generalizing H v with
  | zero => simpa only [poly,Finset.range_zero,Finset.sum_empty,sub_zero,pow_zero,mul_one] using hd v hv
  | succ n ih =>
    have hr := (abs_nonneg _).trans hv
    have hc := (norm_nonneg _).trans (hd v hv)
    let f := fun u => H 0 (u,x) - poly H (n+1) (u,x)
    have hf (u : ℝ) (hu : u ∈ Icc (-r) r) : HasDerivAt f (next H 0 (u,x) - poly (next H) n (u,x)) u :=
      (hs 0 (Nat.zero_lt_succ _) u (abs_le.mpr hu)).sub (poly_deriv H n (u,x))
    have hb (u : ℝ) (hu : u ∈ Icc (-r) r) : ‖deriv f u‖ ≤ C*r^n := by
      rw [(hf u hu).deriv]
      exact ih (next H) (fun j hj => hs _ (Nat.succ_lt_succ hj)) hd u (abs_le.mpr hu)
    have h := (convex_Icc (-r) r).norm_image_sub_le_of_norm_deriv_le
      (fun u hu => (hf u hu).differentiableAt) hb
      (show 0 ∈ Icc (-r) r from ⟨neg_nonpos.mpr hr,hr⟩) (abs_le.mp hv)
    rw [show f 0 = 0 from sub_eq_zero.mpr (poly_zero H n x).symm,sub_zero,sub_zero,Real.norm_eq_abs] at h
    rw [pow_succ,← mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left hv (mul_nonneg hc (pow_nonneg hr _)))

end Hilbert16.Flags.TrialSegment

namespace Hilbert16.Flags.Gaussian.Data
open Complex
variable {m : ℕ} (D : Data m)

def vertical (k : ℕ) (p : ℝ × Unit) := I^k * D.path k (point D.center p.1)

lemma vertical_deriv (k : ℕ) (v : ℝ) :
    HasDerivAt (fun x => D.vertical k (x,())) (D.vertical (k+1) (v,())) v := by
  have hd := ((D.deriv k _).scomp v (point_deriv D.center v)).const_mul (I^k)
  simpa only [vertical,pow_succ,mul_assoc,comp_apply,smul_eq_mul] using hd

def taylor (v : ℝ) := TrialSegment.poly D.vertical (m+1) (v,())

lemma taylor_eq (h : D.jetRate ≠ 0) (v : ℝ) : D.taylor v = (↑(D.limit+D.offset):ℂ) +
    ∑ j : Fin m, TrialSegment.divided (j.val+1) v • (I^(j.val+1) * (D.jets j:ℂ)) := by
  unfold taylor TrialSegment.poly
  rw [← Fin.sum_univ_eq_sum_range,Fin.sum_univ_succ]
  simp [vertical,point,TrialSegment.divided,D.anchor,D.prescribed h]

theorem taylor_bound (m : ℕ) (T : ℝ) : ∃ M ≥ 0,∀ (D : Data m) (v : ℝ),
    1 ≤ D.jetRate → D.valueRate ∈ Icc 0 D.jetRate → D.jetRate * |v| ≤ T →
    ‖D.path 0 (point D.center v) - D.taylor v‖ ≤
      (|D.offset| * D.valueRate^(m+1) + D.cost * D.jetRate^(m+1)) * M * |v|^(m+1) := by
  obtain ⟨M,hM,hm⟩ := jet_bound m (m+1) T
  refine ⟨M,hM,fun D v hc hd hv => ?_⟩
  have ht (t : ℝ) (hh : |t| ≤ |v|) : ‖D.vertical (m+1) (t,())‖ ≤
      (|D.offset| * D.valueRate^(m+1) + D.cost * D.jetRate^(m+1)) * M := by
    rw [vertical,norm_mul,norm_pow,norm_I,one_pow,one_mul]
    have h := hm D (point D.center t) hc hd (by
      simpa only [point_im] using (mul_le_mul_of_nonneg_left hh (zero_le_one.trans hc)).trans hv)
    simpa only [base,Nat.add_one_ne_zero,ite_false,sub_zero] using h
  have h := TrialSegment.strip_bound D.vertical (m+1) () (fun j _ t _ => D.vertical_deriv j t) ht v le_rfl
  simpa only [vertical,pow_zero,one_mul,taylor] using h

end Hilbert16.Flags.Gaussian.Data

