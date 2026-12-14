module

public import Hilbert16.Flags.SideAlgebra

@[expose] public section

/-! Signed monomials have the expected order up to the side
when the buffer threshold can depend on the requested slack. -/

noncomputable section
open Function Set Filter Topology Asymptotics
namespace Hilbert16.Flags.Layout
open Transfer Generated
variable {α : Type*} {Y : Type} {l : Filter α} {f : Frame α} {n q : ℕ}
  (L : Layout f l n) [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  (bg : Fin (n+1) → Y → ℂ) {J : Set Y}

lemma side_ordinary (i : Fin (n+1)) {v : Y → ℂ} (hv : ContinuousOn v J) :
    Expansion.Subexponential (L.sideFilter bg J i) (height i) (v ∘ Prod.snd) := by
  intro a ha
  refine ⟨0,?_⟩
  refine ⟨0,?_⟩
  filter_upwards [] with A β m _ B U p T ord K hi
  obtain ⟨C,hC⟩ := hi.band.compact.exists_bound_of_continuousOn (hv.mono hi.subset)
  have h := Real.tendsto_exp_atTop.comp (((T.re_large i 0).mono_left (T.flank_le i 0)).const_mul_atTop ha)
  filter_upwards [h.eventually_ge_atTop C,(hi.band.higher (Fin.zero_le i)).mem.filter_mono (T.flank_le i 0)] with x hx hy
  change ‖v (ord x)‖ ≤ Real.exp (0 - -a * T.re i x)
  rw [neg_mul,zero_sub,neg_neg]
  exact (hC _ hy).trans hx

lemma side_character (hq : q+1 ≤ n+1) (e : Exponent (q+1)) {r : ℝ} (hr : r < Exponent.head e) :
    Expansion.Estimate (L.sideFilter bg J (top hq)) (height (top hq))
      (character (fun j => coord (down hq j)) (.ofAdd e)) r := by
  let k := L.sideFilter bg J (top hq)
  let Z := fun j => coord (Y := Y) (down hq j)
  have he : Generated.heights Z 0 = height (top hq) := by
    change height (down hq 0) = _
    rw [down_zero]
  have hj (j : Fin (q+1)) (hj : j ≠ 0) (_ : ofLex e j ≠ 0) : Generated.heights Z j =o[k] Generated.heights Z 0 :=
    L.side_separated bg J (top hq) (down_lt hq (pos_iff_ne_zero.mpr hj)) (down_le _ _)
  have ho := dominant_sum (b := 0) (isLittleO_zero _ _) hj
  rw [add_zero,← charge_re,he] at ho
  refine ⟨0,?_⟩
  filter_upwards [ho.bound (sub_pos.mpr hr),(L.side_large bg J (top hq) le_rfl).eventually_ge_atTop 0] with w hw h₀
  change ‖(charge Z e w).re - Exponent.head e * height (top hq) w‖ ≤ _ at hw
  rw [Real.norm_eq_abs,Real.norm_of_nonneg h₀] at hw
  change ‖Complex.exp (-charge Z e w)‖ ≤ _
  rw [Complex.norm_exp,Complex.neg_re,Real.exp_le_exp]
  linarith only [(abs_le.mp hw).1]

theorem SideFit.atom (hq : q+1 ≤ n+1) (e : Exponent (q+1)) {g : Y → ℂ} (hg : ContinuousOn g J) :
    L.SideFit bg J (Tree.atom hq e g) (top hq) := by
  refine SideFit.make fun r => ?_
  by_cases hr : Exponent.head e ≤ r
  · refine ⟨0,?_⟩
    refine ⟨0,?_⟩
    filter_upwards [] with A β m _ B U p T ord K hi
    have he := T.sideTail_eq L (D := Tree.atom hq e g) ord hq r
    rw [T.sideError_atom,ite_eq_left hr] at he
    refine .of_forall fun x => ?_
    change ‖T.eval ord (sideTail (top hq) (Tree.atom hq e g) r) x‖ ≤ _
    rw [he,Pi.zero_apply,norm_zero]
    exact (Real.exp_pos _).le
  obtain ⟨s,hs,ht⟩ := exists_between (lt_of_not_ge hr)
  have h : Expansion.Estimate (L.sideFilter bg J (top hq)) (height (top hq)) (Tree.atom hq e g).root r := by
    rw [Tree.atom_root]
    change Expansion.Estimate _ _ (character (fun j => coord (down hq j)) (.ofAdd e) * (g ∘ Prod.snd)) _
    rw [mul_comm]
    exact (L.side_character bg hq e ht).mul_subexponential (L.side_ordinary bg _ hg) hs
  apply h.mono
  refine ⟨0,?_⟩
  filter_upwards [] with A β m _ B U p T ord K hi
  have he := T.sideTail_eq L (D := Tree.atom hq e g) ord hq r
  rw [T.sideError_atom,ite_eq_right hr] at he
  exact .of_forall fun x => le_of_eq (congrArg norm (congrFun he x))

end Hilbert16.Flags.Layout
