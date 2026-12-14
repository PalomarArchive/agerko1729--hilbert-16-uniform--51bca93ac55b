module

public import Hilbert16.Interior.BaseForm

@[expose] public section

/-! # Noncancelling sums and polynomial coefficients -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Base

variable {α X : Type} {F : Setting α X} {z u k : X → ℂ} {v : ℂ}

namespace Form

theorem noncancel (h : Form F z) (g : Form F u) (hk : Germ F k v) {C : ℝ}
    (hc : ∀ᶠ x in F.filter, max ‖z x‖ ‖u x‖ ≤ C*‖z x+u x*k x‖) :
    Form F (fun x => z x+u x*k x) := by
  have hm : ∃ w : X → ℂ, Form F w ∧ ∀ᶠ x in F.filter, ‖w x‖ = max ‖z x‖ ‖u x‖ := by
    by_cases hh : ∀ᶠ x in F.filter, ‖z x‖ ≤ ‖u x‖
    · exact ⟨u,g,hh.mono fun _ h => (max_eq_right h).symm⟩
    exact ⟨z,h,(Ultrafilter.eventually_not.mpr hh).mono fun _ h => (max_eq_left (le_of_not_ge h)).symm⟩
  obtain ⟨w,hw,hm⟩ := hm
  by_cases hh : ∀ᶠ x in F.filter, w x = 0
  · refine (const F 0).congr ?_
    filter_upwards [hm,hh] with x hm hh
    have he : ‖z x‖ ≤ 0 ∧ ‖u x‖ ≤ 0 := max_le_iff.mp (by simpa [hh] using hm.ge)
    simp [norm_le_zero_iff.mp he.1,norm_le_zero_iff.mp he.2]
  have hn := Ultrafilter.eventually_not.mpr hh
  have he : ∀ᶠ x in F.filter, ‖z x / w x‖ ≤ 1 ∧ ‖u x / w x‖ ≤ 1 := by
    filter_upwards [hm,hn] with x hm hn
    simp only [norm_div,div_le_one (norm_pos_iff.mpr hn)]
    exact max_le_iff.mp hm.ge
  obtain ⟨a,ha⟩ := (h.div hw).bounded (he.mono fun _ h => h.1)
  obtain ⟨b,hb⟩ := (g.div hw).bounded (he.mono fun _ h => h.2)
  have hu := ha.add (hb.mul hk)
  have he : ∀ᶠ x in F.filter, w x*(z x/w x+u x/w x*k x) = z x+u x*k x := by
    filter_upwards [hn] with x hn
    field_simp
  have hp : 1 ≤ C*‖a+b*v‖ := by
    apply ge_of_tendsto (tendsto_const_nhds.mul hu.limit.norm)
    filter_upwards [hm,hn,he,hc] with x hm hn he hc
    rw [← hm,← he,norm_mul,mul_left_comm] at hc
    exact le_of_mul_le_mul_left (by simpa only [mul_one] using hc) (norm_pos_iff.mpr hn)
  exact (hw.mul (hu.form (by rintro he; norm_num [he] at hp))).congr he

theorem offset (F : Setting α X) : Form F (fun x => ((F.variableAt x-F.reference x:ℝ):ℂ)) := by
  by_cases h : ∀ᶠ x in F.filter, F.reference x ≤ F.variableAt x
  · exact (clock F).congr (h.mono fun _ h => by simp [Setting.clock,abs_of_nonneg (sub_nonneg.mpr h)])
  refine ((const F (-1)).mul (clock F)).congr ?_
  filter_upwards [Ultrafilter.eventually_not.mpr h] with x hx
  simp [Setting.clock,abs_of_neg (sub_neg.mpr (lt_of_not_ge hx))]

theorem linear (F : Setting α X) (a : α → ℂ) : Form F (fun x => F.variableAt x - a (F.parameter x)) := by
  have ht (x) : (F.reference x:ℂ)-a (F.parameter x) + (↑(F.variableAt x-F.reference x):ℂ)*1 =
      F.variableAt x-a (F.parameter x) := by push_cast; ring
  have hb := parameter F (fun p r => (r:ℂ)-a p)
  refine (hb.noncancel (offset F) (Germ.const F 1) (C := 2) ?_).congr (.of_forall ht)
  filter_upwards [F.nearest (fun p => (a p).re)] with x hx
  rw [ht]
  have he : ‖(↑(F.variableAt x-F.reference x):ℂ)‖ ≤ ‖F.variableAt x-a (F.parameter x)‖ := by
    simpa only [Complex.norm_real,Real.norm_eq_abs] using
      hx.trans (Complex.abs_re_le_norm (F.variableAt x-a (F.parameter x)))
  have hi := norm_sub_le ((F.variableAt x:ℂ)-a (F.parameter x)) (↑(F.variableAt x-F.reference x):ℂ)
  rw [show (F.variableAt x:ℂ)-a (F.parameter x)-↑(F.variableAt x-F.reference x) =
      (F.reference x:ℂ)-a (F.parameter x) by push_cast; ring] at hi
  exact max_le (by linarith) (by linarith [norm_nonneg ((F.variableAt x:ℂ)-a (F.parameter x))])

private theorem factor (p : Polynomial ℂ) :
    ∃ (a : ℂ) (q : Polynomial ℂ), p.natDegree ≠ 0 →
      p = (Polynomial.X-Polynomial.C a)*q ∧ q.natDegree < p.natDegree := by
  by_cases h : p.natDegree = 0
  · exact ⟨0,0,fun he => (he h).elim⟩
  have hn : p ≠ 0 := by rintro rfl; simp at h
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root p (by simpa [Polynomial.degree_eq_natDegree hn] using h)
  obtain ⟨q,hq⟩ := Polynomial.dvd_iff_isRoot.mpr ha
  refine ⟨a,q,fun _ => ⟨hq,?_⟩⟩
  rw [hq] at hn ⊢
  rw [Polynomial.natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
    Polynomial.natDegree_X_sub_C]
  omega

theorem polynomial (F : Setting α X) (n : ℕ) (p : α → Polynomial ℂ)
    (hn : ∀ᶠ x in F.filter, (p (F.parameter x)).natDegree ≤ n) :
    Form F (fun x => (p (F.parameter x)).eval (F.variableAt x)) := by
  have H (q : α → Polynomial ℂ) (he : ∀ᶠ x in F.filter, (q (F.parameter x)).natDegree = 0) :
      Form F (fun x => (q (F.parameter x)).eval (F.variableAt x)) := by
    refine (parameter F (fun b _ => (q b).coeff 0)).congr ?_
    filter_upwards [he] with x hx
    conv_rhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hx,Polynomial.eval_C]
  induction n generalizing p with
  | zero => exact H _ (hn.mono fun _ h => Nat.eq_zero_of_le_zero h)
  | succ n ih =>
    by_cases he : ∀ᶠ x in F.filter, (p (F.parameter x)).natDegree = 0
    · exact H _ he
    choose a q hq using fun b => factor (p b)
    have hx := (Ultrafilter.eventually_not.mpr he).mono fun x h => hq (F.parameter x) h
    have hb := ih q ((hx.and hn).mono fun _ h => Nat.le_of_lt_succ (h.1.2.trans_le h.2))
    refine ((linear F a).mul hb).congr ?_
    filter_upwards [hx] with x hx
    rw [hx.1,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]

end Form
end Hilbert16.Interior.Base
