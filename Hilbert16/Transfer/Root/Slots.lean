module

public import Hilbert16.Transfer.Root.Role

@[expose] public section

/-! Ordinary arguments of the normalized rows. The unit
and the slow ratio are independent on their analytic box. -/

noncomputable section
namespace Hilbert16.Transfer.Sector.Root
open Set Filter Topology Function
variable {I Y : Type} {q Q z w : ℂ} {M b r s t x : ℝ} {σ : Bool}

open Law
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J : Set Y}
abbrev Args (Y : Type) := Y × ℂ × ℂ × ℂ

def box (J : Set Y) := {v : Args Y | v.1∈J ∧ ‖v.2.1‖ < 2 ∧ 1/2 < ‖v.2.2.1‖ ∧ ‖v.2.2.1‖ < 2 ∧ ‖v.2.2.2‖ < 2}
omit [NormedSpace ℂ Y] in
lemma open_box (h : IsOpen J) : IsOpen (box J) := by
  apply (h.preimage continuous_fst).inter
  apply (isOpen_lt (continuous_snd.fst.norm) continuous_const).inter
  apply (isOpen_lt continuous_const (continuous_snd.snd.fst.norm)).inter
  exact (isOpen_lt (continuous_snd.snd.fst.norm) continuous_const).inter (isOpen_lt continuous_snd.snd.snd.norm continuous_const)

variable {L : Law I} {ε μ : ℝ}

structure Scene (L : Law I) (J : Set Y) (b ε μ : ℝ) where
  B : Budget L ε μ
  openJ : IsOpen J
  d : Y → ℂ
  g : Y → I → ℂ
  dhol : AnalyticOnNhd ℂ d J
  hol : ∀ i,AnalyticOnNhd ℂ (fun y => g y i) J
  ready : ∀ y ∈ J,B.Ready (g y) (d y)
  room : 2100+200*tax ≤ μ

namespace Scene
variable (H : Scene L J b ε μ) (k : Role) (out : Bool) (p : Twig I)
  {y : Y} {v : Args Y}

def site (σ : Bool) (y : Y) (q Q : ℂ) : Site I := ⟨L,q,Q,H.d y,H.g y,σ,b⟩
def coef (p : Twig I) (y : Y) := amp (H.g y) (H.d y) p
def activity (out : Bool) (v : Args Y) (j : Pitch) :=
  if out then v.2.2.1^j.1 * (v.2.1/v.2.2.1)^j.2 else 1
def slot (k : Role) (out : Bool) (p : Twig I) (v : Args Y) :=
  H.coef p v.1 * activity out v (L.level p) * (if k=.value then v.2.2.2^L.degree p else 1)

lemma coef_hol (hy : y ∈ J) : AnalyticAt ℂ (H.coef p) y := by
  induction p with
  | seed => exact analyticAt_const
  | alter p ih => exact (H.dhol y hy).mul ih
  | force i p ih => exact (H.hol _ _ hy).mul ih
  | branch i p q hP hQ => exact ((H.hol _ _ hy).mul hP).mul hQ

lemma slot_hol (hv : v ∈ box J) : AnalyticAt ℂ (H.slot k out p) v := by
  have ha := (H.coef_hol p hv.1).comp_of_eq (analyticAt_fst (p:=v)) rfl
  have hb : AnalyticAt ℂ (fun w : Args Y => activity out w (L.level p)) v := by
    cases out
    · exact analyticAt_const
    have hx : AnalyticAt ℂ (fun v : Args Y => v.2.2.1) v := analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)
    have hu : AnalyticAt ℂ (fun v : Args Y => v.2.1) v := analyticAt_fst.comp analyticAt_snd
    exact (hx.pow _).mul ((hu.div hx (norm_pos_iff.mp (by linarith [hv.2.2.1]))).pow _)
  have hc : AnalyticAt ℂ (fun w : Args Y => if k=.value then w.2.2.2^L.degree p else 1) v := by
    by_cases h : k=.value
    · simp only [ite_eq_left h]
      exact (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd)).pow _
    simp only [ite_eq_right h]
    exact analyticAt_const
  exact (ha.mul hb).mul hc

lemma slot_le (hv : v ∈ box J) :
    ‖H.slot k out p v‖ ≤ ‖H.coef p v.1‖*2*Real.exp (8*L.extent p) := by
  have h := L.size_est p
  have hu : ‖v.2.1/v.2.2.1‖ ≤ 4 := by
    rw [norm_div,div_le_iff₀ (by linarith [hv.2.2.1])]
    linarith [hv.2.1,hv.2.2.1]
  have hh : ‖activity out v (L.level p)‖ ≤ (4:ℝ)^L.extent p := by
    cases out
    · simpa [activity] using one_le_pow₀ (n:=L.extent p) (by norm_num : (1:ℝ) ≤ 4)
    simp only [activity,↓reduceIte,norm_mul,norm_pow]
    refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) h.2.2)
    rw [pow_add]
    gcongr
    linarith [hv.2.2.2.1]
  have hz : ‖if k=.value then v.2.2.2^L.degree p else 1‖ ≤ (2:ℝ)^(L.extent p+1) := by
    split_ifs
    · rw [norm_pow]; refine le_trans ?_ (pow_le_pow_right₀ (by norm_num) h.2.1)
      exact pow_le_pow_left₀ (norm_nonneg _) hv.2.2.2.2.le _
    rw [norm_one]; exact one_le_pow₀ (by norm_num)
  unfold slot
  rw [norm_mul,norm_mul]
  calc
    _ ≤ ‖H.coef p v.1‖*(4:ℝ)^L.extent p * 2^(L.extent p+1) := by gcongr
    _ = ‖H.coef p v.1‖*2*(8:ℝ)^L.extent p := by rw [pow_succ,show (8:ℝ)=4*2 by norm_num,mul_pow]; ring
    _ ≤ _ := by rw [mul_comm (8:ℝ),Real.exp_nat_mul]; gcongr; linarith [Real.add_one_le_exp 8]

end Scene
end Hilbert16.Transfer.Sector.Root

