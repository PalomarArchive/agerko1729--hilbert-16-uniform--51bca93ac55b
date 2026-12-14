module

public import Hilbert16.Interior.Decisions
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! # Division and real rational powers in homogeneous coordinates -/

noncomputable section
open Set
namespace Hilbert16.Projection.Known

variable {α E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {s : α → Set E} {f g : α → E → ℝ}

private theorem inversion : Known (fun _ : α => univ) (fun _ (t : ℝ) => t⁻¹) := by
  have h := ident (Encoded.univ (α := α) (E := ℝ × ℝ))
  have z := const h.domain (0:ℝ)
  have he := (((h.fst.mul h.snd).eq (const h.domain 1)).or ((h.fst.eq z).and (h.snd.eq z))).yes
  unfold Known
  convert he using 1
  ext a ⟨x,y⟩
  simp only [whereAt,mem_univ,true_and,mem_ofPred_eq]
  by_cases hx : x = 0
  · simp [hx]
  simp only [hx,false_and,or_false,← one_div,eq_div_iff hx,mul_comm]

omit [FiniteDimensional ℝ E] in
theorem inv (h : Known s f) : Known s (fun a x => (f a x)⁻¹) :=
  h.compose inversion (fun _ _ _ => mem_univ _)

theorem div (h : Known s f) (k : Known s g) : Known s (fun a x => f a x/g a x) := by
  simpa only [div_eq_mul_inv] using h.mul k.inv

theorem zpow (h : Known s f) (n : ℤ) : Known s (fun a x => f a x^n) := by
  cases n with
  | ofNat n => exact h.pow n
  | negSucc n => exact (h.pow (n+1)).inv

private theorem root (n : ℕ) (hn : n ≠ 0) :
    Known (fun _ : α => Ici 0) (fun _ (x : ℝ) => x^((n:ℝ)⁻¹)) := by
  have h := ident (Encoded.univ (α := α) (E := ℝ × ℝ))
  have z := const h.domain (0:ℝ)
  have he := ((z.le h.fst).and ((z.le h.snd).and ((h.snd.pow n).eq h.fst))).yes
  unfold Known
  convert he using 1
  ext a ⟨x,y⟩
  simp only [whereAt,mem_univ,true_and,mem_Ici,mem_ofPred_eq]
  refine and_congr_right fun hx => ?_
  have hp := Real.rpow_nonneg hx ((n:ℝ)⁻¹)
  have hv := Real.rpow_inv_natCast_pow hx hn
  exact ⟨fun h => h.symm ▸ ⟨hp,hv⟩,fun h => (pow_left_inj₀ h.1 hp hn).mp (h.2.trans hv.symm)⟩

theorem rpow (h : Known s f) (hf : ∀ a x, x ∈ s a → 0 ≤ f a x) (q : ℚ) :
    Known s (fun a x => f a x ^ (q:ℝ)) := by
  have he := h.compose (root q.den q.den_pos.ne') hf
  refine (he.zpow q.num).congr fun a x hx => ?_
  rw [← Real.rpow_intCast,← Real.rpow_mul (hf _ _ hx),Rat.cast_def,div_eq_inv_mul]

theorem abs (h : Known s f) : Known s (fun a x => |f a x|) := by
  have he := (h.pow 2).compose (root 2 (by norm_num)) (fun _ _ _ => mem_Ici.mpr (sq_nonneg _))
  refine he.congr fun a x _ => ?_
  simpa [Real.sqrt_eq_rpow] using Real.sqrt_sq_eq_abs (f a x)

variable {z : α → E → ℂ}

omit [FiniteDimensional ℝ E] in
theorem re (h : Known s z) : Known s (fun a x => (z a x).re) := h.clm Complex.reCLM

omit [FiniteDimensional ℝ E] in
theorem im (h : Known s z) : Known s (fun a x => (z a x).im) := h.clm Complex.imCLM

omit [FiniteDimensional ℝ E] in
theorem ofReal (h : Known s f) : Known s (fun a x => (f a x:ℂ)) := h.clm Complex.ofRealCLM

theorem norm (h : Known s z) : Known s (fun a x => ‖z a x‖) := by
  have hh : Known s (fun a x => ‖z a x‖^2) := by
    refine ((h.re.mul h.re).add (h.im.mul h.im)).congr fun a x _ => ?_
    rw [Complex.sq_norm]
    rfl
  have he := hh.compose (root 2 (by norm_num)) (fun _ _ _ => mem_Ici.mpr (sq_nonneg _))
  refine he.congr fun a x _ => ?_
  simpa [Real.sqrt_eq_rpow] using Real.sqrt_sq (norm_nonneg (z a x))

theorem ceq (h : Known s z) : Decision s (fun a x => z a x = 0) :=
  (h.norm.eq (const h.domain 0)).congr fun _ _ _ => norm_eq_zero

end Hilbert16.Projection.Known
