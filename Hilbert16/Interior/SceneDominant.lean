module

public import Hilbert16.Interior.SceneResolve

@[expose] public section

/-! # Dominant coefficients and a compatible scale at a tie -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Scalar

variable {X : Type} {F : Ultrafilter X} {m : ℕ}

theorem norm_limit {E : Type} [NormedAddCommGroup E] [ProperSpace E] {f : X → E}
    {l : ℝ} (h : Tendsto (fun x => ‖f x‖) F (𝓝 l)) :
    ∃ a, ‖a‖ = l ∧ Tendsto f F (𝓝 a) := by
  obtain ⟨a,ha⟩ := bounded_limit ((h.eventually_lt_const (lt_add_one l)).mono fun _ h => h.le)
  exact ⟨a,tendsto_nhds_unique ha.norm h,ha⟩

theorem normal_limit {a : X → Coeff m} (ha : ∀ᶠ x in F, a x ≠ 0) :
    ∃ (i : Fin (m+1)) (n : Coeff m), (∀ᶠ x in F, a x i ≠ 0) ∧ n i = 1 ∧
      Tendsto (fun x => (a x i)⁻¹ • a x) F (𝓝 n) := by
  obtain ⟨i,hi⟩ := eventually_max (F := F) (fun i x => ‖a x i‖)
  have hp : ∀ᶠ x in F, a x i ≠ 0 := by
    filter_upwards [hi,ha] with x hi hx he
    exact hx (funext fun k => norm_le_zero_iff.mp (by simpa [he] using hi k))
  have hb : ∀ᶠ x in F, ‖(a x i)⁻¹ • a x‖ ≤ 1 := by
    filter_upwards [hi,hp] with x hi hx
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => ?_
    simp only [Pi.smul_apply,smul_eq_mul,← div_eq_inv_mul,norm_div,div_le_one (norm_pos_iff.mpr hx),hi]
  obtain ⟨n,hn⟩ := bounded_limit hb
  refine ⟨i,n,hp,?_,hn⟩
  exact tendsto_nhds_unique (tendsto_pi_nhds.mp hn i) (tendsto_const_nhds.congr'
    (hp.mono fun x h => (inv_mul_cancel₀ h).symm))

variable {α : Type} {U : Generic α} (D : Coordinate U) (a : Line α → Coeff m)

def terms (x : Point α) := dilate (a (project x)) (D.sample x)

def Dominant (i : Fin (m+1)) := (∀ᶠ z in U.base, a z i ≠ 0) ∧
  ∀ k, k ≠ i → Tendsto (fun x => terms D a x k/terms D a x i) U.filter (𝓝 0)

def Comparable (C : Clock U) := ∃ (S : Scale C) (l : ℝ), l ≠ 0 ∧
  Tendsto (fun x => D.sample x/S.s (project x)) U.filter (𝓝 l)

variable {D a}

theorem compare_of_tie (C : Clock U) (ha : ∀ i, Expr U (fun z => a z i))
    {k i : Fin (m+1)} (hi : k < i) {r : ℂ} (hr : r ≠ 0)
    (ht : Tendsto (fun x => terms D a x i/terms D a x k) U.filter (𝓝 r)) :
    Comparable D C := by
  let p := i.val-k.val
  have hp : p ≠ 0 := Nat.sub_ne_zero_of_lt hi
  let q := fun z => ‖a z k/a z i‖ ^ (p:ℝ)⁻¹
  have hq : RealExpr U q := by
    simpa only [RealExpr,q,Base.power,Pi.div_apply,Rat.cast_inv,Rat.cast_natCast] using
      ((ha k).div (ha i)).absPower (p:ℚ)⁻¹
  have hm : ∀ᶠ z in U.line, a z k ≠ 0 ∧ a z i ≠ 0 := by
    change ∀ᶠ x in U.filter, a (project x) k ≠ 0 ∧ a (project x) i ≠ 0
    filter_upwards [ht.eventually_ne hr] with x h
    constructor <;> intro he <;> simp [terms,dilate,he] at h
  have hn : ∀ᶠ z in U.line, 0 < q z :=
    hm.mono fun _ h => Real.rpow_pos_of_pos (norm_pos_iff.mpr (div_ne_zero h.1 h.2)) _
  have he : ∀ᶠ x in U.filter, (‖D.sample x/q (project x)‖)^p = ‖terms D a x i/terms D a x k‖ := by
    filter_upwards [show ∀ᶠ x in U.filter, 0 < q (project x) from hn,D.nonzero] with x h h'
    have h₁ : q (project x)^p = ‖a (project x) k/a (project x) i‖ :=
      Real.rpow_inv_natCast_pow (norm_nonneg _) hp
    rw [norm_div,div_pow,Real.norm_of_nonneg h.le,h₁]
    simp only [terms,dilate,norm_div,norm_mul,norm_pow,Complex.norm_real,p,
      pow_sub₀ _ (norm_ne_zero_iff.mpr h') (show k.val ≤ i.val from hi.le)]
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring
  have hlim := ht.norm.rpow_const (p := (p:ℝ)⁻¹) (.inl (norm_ne_zero_iff.mpr hr))
  have hh : Tendsto (fun x => ‖D.sample x/q (project x)‖) U.filter (𝓝 (‖r‖^(p:ℝ)⁻¹)) := by
    refine hlim.congr' ?_
    filter_upwards [he] with x h
    rw [← h,Real.pow_rpow_inv_natCast (norm_nonneg _) hp]
  obtain ⟨l,hl,hv⟩ := norm_limit hh
  have hl' : l ≠ 0 := norm_pos_iff.mp (hl.symm ▸ Real.rpow_pos_of_pos (norm_pos_iff.mpr hr) _)
  obtain ⟨S,u,hu,ht⟩ := Scale.prepare C hq hn
  have hw : Tendsto (fun x => q (project x)/S.s (project x)) U.filter (𝓝 u) := ht
  refine ⟨S,l*u,mul_ne_zero hl' hu.ne',(hv.mul hw).congr' ?_⟩
  exact (show ∀ᶠ x in U.filter, 0 < q (project x) from hn).mono fun x h => div_mul_div_cancel₀ h.ne'

theorem split (C : Clock U) (ha : ∀ i, Expr U (fun z => a z i)) (hn : ∀ᶠ z in U.line, a z ≠ 0) :
    (∃ i, Dominant D a i) ∨ Comparable D C := by
  have he : ∀ᶠ x in U.filter, terms D a x ≠ 0 := by
    filter_upwards [show ∀ᶠ x in U.filter, a (project x) ≠ 0 from hn,D.nonzero] with x h h'
    exact dilate_nonzero h (Complex.ofReal_ne_zero.mpr h')
  obtain ⟨i,n,hi,_,ht⟩ := normal_limit he
  have hl (k) : Tendsto (fun x => terms D a x k/terms D a x i) U.filter (𝓝 (n k)) := by
    simpa only [div_eq_inv_mul,Pi.smul_apply,smul_eq_mul] using tendsto_pi_nhds.mp ht k
  by_cases hp : ∀ k, k ≠ i → n k = 0
  · have hh : ∀ᶠ z in U.line, a z i ≠ 0 := hi.mono fun _ h => left_ne_zero_of_mul h
    exact .inl ⟨i,(ha i).control.lift_ne hh,fun k hk => by rw [← hp k hk]; exact hl k⟩
  right
  push Not at hp
  obtain ⟨k,hk,hn⟩ := hp
  rcases lt_or_gt_of_ne hk with h|h
  · exact compare_of_tie C ha h (inv_ne_zero hn) (by simpa only [inv_div] using (hl k).inv₀ hn)
  exact compare_of_tie C ha h hn (hl k)

end Hilbert16.Interior.Scene

