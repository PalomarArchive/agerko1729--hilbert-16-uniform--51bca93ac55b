module

public import Hilbert16.Connectors.Expansion

@[expose] public section

/-!
# The connector trace of a physical trajectory

Compare the physical ordinate with the normalized solution
at the varying abscissa. Both solve the same auxiliary
equation along the given trajectory. No inverse function for
the abscissa or uniform positive lower bound on speed is needed.
-/

namespace Hilbert16.Connector

open Dulac Filter Set
open scoped Topology

noncomputable section

variable {d : ℕ}

theorem analytic_val_at (p : Coeff d) (x : Plane) : AnalyticAt ℝ (val p) x :=
  (analytic_val _).comp (analyticAt_const.prod analyticAt_id)

theorem analytic_system (p : Data d) (x : Plane) : AnalyticAt ℝ (system p) x :=
  (analytic_val_at p.1 _).prod (analytic_val_at p.2 _)

def size (q e : Plane) := Real.sqrt (e.1 - q.1)

def admissible (A : Transfer d) (p : Data d) (q e : Plane) : Prop :=
  0 < val p.1 q ∧ q.1 < e.1 ∧ ‖normalize p q (size q e)‖ < A.radius / 2

def prediction (A : Transfer d) (p : Data d) (q : Plane) (r s : ℝ) :=
  q.2 + r * A.z ((normalize p q r,0),s)

def residual (A : Transfer d) (p : Data d) (q e : Plane) :=
  prediction A p q (size q e) 1 - e.2

theorem valid_input (A : Transfer d) (p : Data d) {q e : Plane} (h : admissible A p q e) :
    ‖((normalize p q (size q e),0) : Data d × ℝ)‖ < A.radius := by
  rw [Prod.norm_def]
  exact max_lt (h.2.2.trans (half_lt_self A.pos)) (by simpa using A.pos)

theorem mono {p : Data d} {a b : ℝ} {γ : ℝ → Plane}
    (hd : ∀ t ∈ Icc a b, HasDerivAt γ (system p (γ t)) t)
    (hp : ∀ t ∈ Icc a b, 0 < val p.1 (γ t)) :
    StrictMonoOn (fun t => (γ t).1) (Icc a b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun t ht => (hd t ht).continuousAt.fst.continuousWithinAt)
  intro t ht
  have h := (hd t (interior_subset ht)).hasFDerivAt.fst.hasDerivAt.deriv
  rw [h]
  simpa [system] using hp _ (interior_subset ht)

theorem trace (A : Transfer d) {p : Data d} {a b : ℝ} {γ : ℝ → Plane} (hab : a < b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt γ (system p (γ t)) t)
    (hp : ∀ t ∈ Icc a b, 0 < val p.1 (γ t))
    (h : admissible A p (γ a) (γ b)) :
    ∀ t ∈ Icc a b, (γ t).2 = prediction A p (γ a) (size (γ a) (γ b))
      (((γ t).1 - (γ a).1) / (size (γ a) (γ b))^2) := by
  let q := γ a
  let r := size q (γ b)
  have hr : 0 < r := Real.sqrt_pos.mpr (sub_pos.mpr h.2.1)
  have hr' : r^2 = (γ b).1-q.1 := Real.sq_sqrt (sub_nonneg.mpr h.2.1.le)
  have hn := h.1.ne'
  let c : Data d × ℝ := (normalize p q r,0)
  have hc : ‖c‖ < A.radius := valid_input A p h
  let s := fun t => ((γ t).1-q.1)/r^2
  let y := fun t => q.2+r*A.z (c,s t)
  have hmono := (mono hd hp).monotoneOn
  have hs (t) (ht : t ∈ Icc a b) : s t ∈ Icc 0 1 := by
    have h₁ := hmono (left_mem_Icc.mpr hab.le) ht ht.1
    have h₂ := hmono ht (right_mem_Icc.mpr hab.le) ht.2
    refine ⟨div_nonneg (sub_nonneg.mpr h₁) (sq_nonneg r),(div_le_one (sq_pos_of_pos hr)).mpr ?_⟩
    rw [hr']
    exact sub_le_sub_right h₂ _
  have he (t) : chart q r (s t,A.z (c,s t)) = ((γ t).1,y t) := by
    refine Prod.ext ?_ rfl
    change q.1 + r^2 * (((γ t).1-q.1)/r^2) = (γ t).1
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 hr.ne')]
    abel
  have hh (t) (ht : t ∈ Icc a b) : val p.1 ((γ t).1,y t) ≠ 0 := by
    have hD := (A.regular c hc _ (hs t ht))
    change 1/2 < den (normalize p q r) _ at hD
    rw [den_normalize,he] at hD
    intro hz
    rw [hz,zero_div] at hD
    norm_num at hD
  let X := fun w : Plane × ℝ => (system p w.1,
    val p.1 w.1 * val p.2 (w.1.1,w.2) / val p.1 (w.1.1,w.2))
  let F := fun v : ℝ × (Plane × ℝ) => X v.2
  have hX (w : Plane × ℝ) (hv : val p.1 (w.1.1,w.2) ≠ 0) : AnalyticAt ℝ F (0,w) := by
    have hu : AnalyticAt ℝ (fun v : Plane × ℝ => (v.1.1,v.2)) w :=
      (analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd
    have h' : AnalyticAt ℝ X w := ((analytic_system p _).comp analyticAt_fst).prod
      ((((analytic_val_at p.1 _).comp analyticAt_fst).mul
        ((analytic_val_at p.2 _).comp hu)).div ((analytic_val_at p.1 _).comp hu) hv)
    exact h'.comp_of_eq analyticAt_snd rfl
  have h₁ : ∀ t ∈ Icc a b, GermFlow.Solution F 0 (fun t => (γ t,(γ t).2)) t := by
    intro t ht
    have hv := (hp t ht).ne'
    refine ⟨(hd _ ht).prodMk ?_,hX _ hv⟩
    have hv' := (hd _ ht).hasFDerivAt.snd.hasDerivAt
    refine hv'.congr_deriv ?_
    simp [system,hv]
  have h₂ : ∀ t ∈ Icc a b, GermFlow.Solution F 0 (fun t => (γ t,y t)) t := by
    intro t ht
    refine ⟨(hd _ ht).prodMk ?_,hX _ (hh _ ht)⟩
    have hu : HasDerivAt s (val p.1 (γ t) / r^2) t := by
      refine (((hd _ ht).hasFDerivAt.fst.hasDerivAt.sub_const q.1).div_const _).congr_deriv ?_
      simp [system]
    have hv := (A.ode c hc _ (hs t ht)).comp t hu
    refine ((hv.const_mul r).const_add q.2).congr_deriv ?_
    change r * (num (normalize p q r) (s t,A.z (c,s t)) / den (normalize p q r) (s t,A.z (c,s t)) *
      (val p.1 (γ t) / r^2)) = val p.1 (γ t) * val p.2 ((γ t).1,y t) / val p.1 ((γ t).1,y t)
    rw [num_normalize,den_normalize,he]
    have hn' : val p.1 q ≠ 0 := hn
    field_simp [hh t ht]
  have hinit : (γ a,(γ a).2) = (γ a,y a) := by
    simp [y,s,q,A.initial _ hc,c]
  exact fun _ ht => congrArg Prod.snd (GermFlow.Solution.unique h₁ h₂ hinit ht)

theorem exact_match (A : Transfer d) {p : Data d} {a b : ℝ} {γ : ℝ → Plane} (hab : a < b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt γ (system p (γ t)) t)
    (hp : ∀ t ∈ Icc a b, 0 < val p.1 (γ t))
    (h : admissible A p (γ a) (γ b)) : residual A p (γ a) (γ b) = 0 := by
  have ht := trace A hab hd hp h b (right_mem_Icc.mpr hab.le)
  have he : (size (γ a) (γ b))^2 = (γ b).1-(γ a).1 :=
    Real.sq_sqrt (sub_nonneg.mpr h.2.1.le)
  rw [he,div_self (sub_pos.mpr h.2.1).ne'] at ht
  exact sub_eq_zero.mpr ht.symm

end
end Hilbert16.Connector
