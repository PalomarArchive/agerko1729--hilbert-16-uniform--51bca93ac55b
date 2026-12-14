module

public import Hilbert16.Flags.Drifting.Chain

@[expose] public section

/-! Uniform estimates on the wider strips used for the
passage between scales. Cubic decay in the transverse coordinate
suffices for a small Cauchy-Green correction there. -/

noncomputable section
open Filter Function Set Complex Topology Asymptotics
open scoped Classical
namespace Hilbert16.Flags.Layout
open CauchyGreen
variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {i j k : Fin (n+1)} {w : β → ℝ} {a : α} {b : Fin (n+1) → ℂ → ℂ} {z : ℂ}

def biggest (L : Layout f l n) (i : Fin (n+1)) (u : Fin (n+1) → ℝ) :=
  let v := fun j => if j ≤ i ∧ L.dep j then u j else 0
  v (Finite.exists_max v).choose

theorem biggest_cases (L : Layout f l n) (i : Fin (n+1)) (u : Fin (n+1) → ℝ) :
    L.biggest i u = 0 ∨ ∃ j ≤ i, L.dep j ∧ L.biggest i u = u j := by
  let v := fun j => if j ≤ i ∧ L.dep j then u j else 0
  let j := (Finite.exists_max v).choose
  change v j = 0 ∨ _
  by_cases h : j ≤ i ∧ L.dep j
  · exact .inr ⟨j,h.1,h.2,ite_eq_left h⟩
  exact .inl (ite_eq_right h)

theorem le_biggest (L : Layout f l n) (u : Fin (n+1) → ℝ) (hj : j ≤ i) (hd : L.dep j) :
    u j ≤ L.biggest i u := by
  let v := fun j => if j ≤ i ∧ L.dep j then u j else 0
  exact (show v j = u j from ite_eq_left ⟨hj,hd⟩).symm.le.trans ((Finite.exists_max v).choose_spec j)

lemma biggest_nonneg (L : Layout f l n) (i : Fin (n+1)) (u : Fin (n+1) → ℝ) :
    0 ≤ L.biggest i u := by
  let v := fun j => if j ≤ i ∧ L.dep j then u j else 0
  exact (show v 0 = 0 from ite_eq_right fun h => L.zero_free h.2).symm.le.trans ((Finite.exists_max v).choose_spec 0)

def baseError (L : Layout f l n) (b : Fin (n+1) → ℂ → ℂ) (i : Fin (n+1)) (z : ℂ) :=
  L.biggest i fun j => ‖dbar (b j) z‖

namespace Ray
variable [l.NeBot] {R : L.Ray m}

lemma log_order (hj : j ≤ i) : R.F j ≤ᶠ[m] R.F i := by
  rcases hj.eq_or_lt with rfl|hj
  · exact .of_forall fun _ => le_rfl
  exact (((R.grows i).2.1 j hj).eventually_ge_atTop 0).mono fun _ he => sub_nonneg.mp he

lemma slow_floor (R : L.Ray m) (i : Fin (n+1)) :
    ∀ᶠ a in m,Real.exp (R.height a) ≤ R.F i a := by
  filter_upwards [log_order (R := R) (Fin.zero_le i),R.far.anchors.mono fun _ h => h.2]
    with a ha hh
  refine le_trans ?_ ha
  rw [R.eq_zero,X,slow,ite_eq_left rfl]
  exact le_mul_of_one_le_left (Real.exp_pos _).le hh

namespace SmoothSlab
variable (h : R.SmoothSlab w i)
include h

lemma defect_bound : ∃ C > 0, ∀ᶠ p in slab m w,
    ‖R.defect i p‖ ≤ C*R.D i p.1 * L.baseError (R.test p.1) i (R.site p) := by
  let δ := fun p : β × ℝ => L.baseError (R.test p.1) i (R.site p)
  have hb (j) (hj : j ≤ i) (hd : L.dep j) :
      (fun p => dbar (R.test p.1 j) (R.site p)) =O[slab m w] δ := by
    refine IsBigO.of_bound' (.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ δ p from L.biggest_nonneg _ _)]
    exact L.le_biggest (fun k => ‖dbar (R.test p.1 k) (R.site p)‖) hj hd
  obtain ⟨C,hb⟩ := (h.propagate hb le_rfl).bound
  refine ⟨max 1 C,lt_max_of_lt_left zero_lt_one,?_⟩
  filter_upwards [hb,slab_fst.eventually ((h.smooth.D_grows i).eventually_ge_atTop 0)] with p he hp
  rw [Pi.mul_apply,comp_apply,Real.norm_of_nonneg (mul_nonneg hp (show 0 ≤ δ p from L.biggest_nonneg _ _)),← mul_assoc] at he
  exact he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) hp) (L.biggest_nonneg _ _))

lemma vertical_bound : ∀ᶠ p in slab m w,
    ‖fderiv ℝ (R.logPath i p) (R.site p) I‖ ≤ 3/2 * R.D i p.1 := by
  have he := (h.smooth.angular _ h.width h.controlled).value
  filter_upwards [he.normalized.norm.eventually_le_const (show ‖I‖ < 3/2 by norm_num),
    slab_fst.eventually he.pos,h.regular] with p he hp hh
  rw [norm_div,base,norm_real,Real.norm_of_nonneg hp.le,div_le_iff₀ hp] at he
  have hd := ((hh i le_rfl).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
    p.2 (point_deriv (R.height p.1) p.2)
  exact hd.deriv ▸ he

end SmoothSlab
end Ray
end Hilbert16.Flags.Layout
