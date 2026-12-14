module

public import Hilbert16.Interior.LinkDStage

@[expose] public section

/-! # Analytic cut parameters and uniform-time subdivisions -/

noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Relax
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {n : ℕ} (B : Damped Q n) (u d : ℝ)

abbrev Z (Q : Type) [NormedAddCommGroup Q] [NormedSpace ℝ Q] (n : ℕ) :=
  ComplexParam (Fin (Module.finrank ℝ Q) → ℂ) n

def rate (i : Fin n) := -B.layers.r i * side (B.layers.endAt i) (if B.layers.endAt i then u else u+d)

def cutZ (w : Z Q n) : Z Q n := (w.1,fun i => w.2.1 i * Complex.exp ((rate B u d i:ℂ)*w.2.2),d*w.2.2)

theorem cutZ_real (w : Coord Q n) : cutZ B u d ((space Q n).toC w) = (space Q n).toC (cut B u d w) := by
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (Complex.ofReal_mul d w.2.2).symm)
  change (w.2.1 i:ℂ) * Complex.exp ((rate B u d i:ℂ) * ↑w.2.2) = ↑(B.layers.cut w.2.1 w.2.2 u d i)
  rw [← Complex.ofReal_mul,← Complex.ofReal_exp,← Complex.ofReal_mul]
  unfold Profile.cut Profile.val layer rate
  congr 3
  ring

omit [FiniteDimensional ℝ Q] in
theorem analytic_cutZ (w : Z Q n) : AnalyticAt ℂ (cutZ B u d) w := by
  have ha : AnalyticAt ℂ (fun z : Z Q n => z.2.1) w := analyticAt_fst.comp analyticAt_snd
  have hL : AnalyticAt ℂ (fun z : Z Q n => z.2.2) w := analyticAt_snd.comp analyticAt_snd
  exact analyticAt_fst.prod ((AnalyticAt.pi fun i => (analyticAt_pi_iff.mp ha i).mul
    (analyticAt_cexp.comp (analyticAt_const.mul hL))).prod (analyticAt_const.mul hL))

theorem continuous_cut : Continuous (cut B u d) := by
  have hc : Continuous (cutZ B u d) := continuous_iff_continuousAt.mpr fun w => (analytic_cutZ B u d w).continuousAt
  have he : cut B u d = (space Q n).re ∘ cutZ B u d ∘ (space Q n).toC := by
    funext w
    simp only [comp_apply,cutZ_real,Transfer.RealForm.left]
  rw [he]
  exact (space Q n).re.continuous.comp (hc.comp (space Q n).toC.continuous)

omit [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] in
theorem close_cut {v : Coord Q n} {p : Q} {δ : ℝ} (hd : 0 ≤ d) (h₀ : u ∈ Time) (h₁ : u+d ∈ Time)
    (hL : 0 ≤ v.2.2) (hq : dist v.1 p < δ) (ha : ‖v.2.1‖ < δ) (hb : d*v.2.2 < δ) :
    dist (cut B u d v) (p,0,0) < δ := by
  simp only [cut,Prod.dist_eq,dist_zero_right,Real.norm_eq_abs,max_lt_iff,abs_of_nonneg (mul_nonneg hd hL)]
  exact ⟨hq,(B.layers.norm_cut _ hL h₀ h₁).trans_lt ha,hb⟩

theorem walk {R : ℝ → Prop} {b δ : ℝ} (hd : 0 < δ) (h₀ : R 0)
    (h : ∀ u d : ℝ, 0 < d → u ∈ Time → u+d ∈ Time → d*b < δ → R u → R (u+d)) : R 1 := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max 0 (b/δ))
  have hs : (0:ℝ) < k := (le_max_left _ _).trans_lt hk
  let a := (k:ℝ)⁻¹
  have ha : 0 < a := inv_pos.mpr hs
  have hm : a*b < δ := by
    rw [show a*b = b/(k:ℝ) by simp [a,div_eq_mul_inv,mul_comm],div_lt_iff₀ hs,mul_comm]
    exact (div_lt_iff₀ hd).mp ((le_max_right _ _).trans_lt hk)
  have he : (k:ℝ)*a = 1 := mul_inv_cancel₀ hs.ne'
  have hi (i : ℕ) (h : i ≤ k) : (i:ℝ)*a ∈ Time :=
    ⟨mul_nonneg (Nat.cast_nonneg _) ha.le,(mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) ha.le).trans_eq he⟩
  have hj (i : ℕ) (hl : i ≤ k) : R ((i:ℝ)*a) := by
    induction i with
    | zero => simpa using h₀
    | succ i ih =>
      have hh : ((i+1:ℕ):ℝ)*a = i*a+a := by push_cast; ring
      rw [hh]
      exact h _ _ ha (hi i (by omega)) (hh ▸ hi (i+1) hl) hm (ih (by omega))
  exact he ▸ hj k le_rfl

end Hilbert16.Interior.Links.Relax

