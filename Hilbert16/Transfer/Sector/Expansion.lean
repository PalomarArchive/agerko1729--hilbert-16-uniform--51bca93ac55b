module

public import Hilbert16.Transfer.Sector.Drift

@[expose] public section

/-! Inversion preserves the coefficient radius, including
the remainder bound at every inverse-power order. -/

noncomputable section
namespace Hilbert16.Transfer.Sector
open Set Filter Topology Metric
variable {f g : ℂ → ℂ} {z w v : ℂ} {Ω : Set ℂ} {M a b t x : ℝ}
variable {P : Plane} {D : Profile} {F G : Kernel} {k C r s u : ℝ}


lemma Kernel.poly_bound (F : Kernel) (D : Profile) (k : ℝ) (hz : z ∈ P.region) (j : ℕ) :
    ‖F.poly D.exp j z‖ ≤ (∑ i ∈ Finset.range j, ‖F.coeff i‖*(2:ℝ)^i)*D.weight k (P.R z) := by
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have h := P.big hz
  have hv : 2/P.R z ≤ 2 := div_le_self (by norm_num) h
  have ht := D.weight_pos k (P.R z)
  rw [Kernel.term,norm_mul,mul_assoc,mul_comm ((2:ℝ)^i)]
  refine mul_le_mul_of_nonneg_left ((D.term_le k hz i).trans ?_) (norm_nonneg _)
  gcongr

lemma Profile.Steep.polynomial (hs : D.Steep P k a) (F : Kernel) (j : ℕ) :
    ∃ W, P.Slow a (F.poly D.exp j) W :=
  ⟨_,hs.slow (F.poly_hol _ _) (Finset.sum_nonneg fun _ _ => by positivity)
    (fun _ hz => F.poly_bound _ _ hz j)⟩

namespace Valid
variable (h : Valid P D k C F M) (hs : D.Steep P k a)
include h hs

lemma forcing : P.Slow a F.funOf (fun z => M*D.weight k (P.R z)) :=
  hs.slow h.hol h.nonneg h.bound

lemma ode (hz : z ∈ P.region) : HasDerivAt (F.invert P D.exp a).funOf
    (F.funOf z - a*(F.invert P D.exp a).funOf z) z :=
  (h.forcing hs).derivative hz

variable (ha : 2 ≤ C*|a|)
include ha
lemma error_inv (j : ℕ) (hz : z ∈ (D.far P k).region) :
    ‖(F.invert P D.exp a).error D.exp j z‖ ≤ 2*Plane.loss/|a| *M * D.cost k C j (P.R z) := by
  let J := D.far P k
  have hf : J.Slow a F.funOf (fun z => M*D.weight k (P.R z)) :=
    hs.far.slow (fun _ hz => h.hol _ (D.near hz)) h.nonneg (fun _ hz => h.bound _ (D.near hz))
  cases j with
  | zero =>
    rw [Kernel.error_zero,D.cost_zero]
    refine (hf.estimate hz).trans ?_
    have := h.nonneg; have := Plane.loss_pos; have := D.weight_pos k (P.R z)
    rw [← mul_assoc]
    gcongr
    linarith
  | succ j =>
    let A (w) := F.drift D.exp a j*power (D.exp-(j+1)) w
    let E := F.error D.exp (j+1)-A
    have hb (w) (hw : w ∈ J.region) : ‖A w‖ ≤ M*D.cost k C (j+1) (P.R w) := by
      rw [show A w = F.drift D.exp a j*power (D.exp-↑(j+1)) w by simp [A],norm_mul]
      exact (mul_le_mul (h.drift ha j) (D.term_le k (D.near hw) (j+1)) (norm_nonneg _)
        (mul_nonneg h.nonneg (D.budget_nonneg h.pos _))).trans_eq (by unfold Profile.cost; ring)
    have hu : J.Slow a E (fun w => 2*M*D.cost k C (j+1) (P.R w)) := by
      refine hs.far.slowCost (fun _ hw => ((hf.hol _ hw).sub (F.poly_hol _ _ _ hw)).sub
        (analyticAt_const.mul (power_hol _ hw))) (by linarith [h.nonneg]) h.pos ?_
      intro w hw
      exact (norm_sub_le _ _).trans ((add_le_add (h.error _ _ hw) (hb _ hw)).trans_eq (by
        change _ = 2*M*D.cost k C (j+1) (P.R w); ring))
    let G := F.invert P D.exp a
    obtain ⟨_,hg⟩ := hs.far.polynomial G (j+1)
    have he : J.solve a (F.funOf-E) z = G.poly D.exp (j+1) z := by
      refine (hf.sub hu).unique hg (fun w hw => (F.poly_deriv hs.nz (D.near hw) j).congr_deriv ?_) hz
      unfold E Kernel.error A G
      simp only [Pi.sub_apply]
      ring
    rw [hf.subtract hu hz] at he
    have hi : G.error D.exp (j+1) z = J.solve a E z := by
      change J.solve a F.funOf z - G.poly D.exp (j+1) z = _
      rw [← he,sub_sub_cancel]
    rw [hi]
    exact (hu.estimate hz).trans_eq (by ring)

theorem invert : Valid P D k C (F.invert P D.exp a) ((2+2*Plane.loss)/|a| *M) := by
  have hh := Plane.loss_pos
  have hM := h.nonneg
  have hv := abs_pos.mpr hs.nz
  refine ⟨by positivity,h.size,h.shift,(h.forcing hs).analytic,?_,?_,?_⟩
  · intro z hz
    refine ((h.forcing hs).estimate hz).trans ?_
    have ht := D.weight_pos k (P.R z)
    rw [← mul_assoc]; gcongr; linarith
  · intro i
    refine (h.response ha i).trans ?_
    have ht := D.budget_nonneg h.pos i
    rw [mul_div_right_comm]; gcongr; linarith
  intro j z hz
  refine (h.error_inv hs ha j hz).trans ?_
  have ht := D.cost_nonneg h.pos (zero_le_one.trans (P.big (D.near hz))) k j
  gcongr
  linarith

end Valid
end Hilbert16.Transfer.Sector

