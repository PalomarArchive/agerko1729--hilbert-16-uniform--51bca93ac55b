module

public import Hilbert16.Interior.ClockSelect

@[expose] public section

/-!
# Anchoring an active time profile

A bounded nonconstant monomial with a nonzero limiting
value determines a parameter-only baseline asymptotic
to the physical clock. The displacement from that
baseline is a smaller Euler clock.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Base

variable {α : Type} {U : Generic α}

def sign (e : Bool) : ℝ := if e then 1 else -1

theorem side_mul (e : Bool) (a x : ℝ) : Base.side e a x = sign e*(x-a) := by
  cases e <;> simp [sign,Base.side]

theorem sign_inv (e : Bool) : sign e*sign e = 1 := by cases e <;> norm_num [sign]

theorem Generic.direction (U : Generic α) (c : α → ℝ) :
    ∃ d, ∀ᶠ z in U.base, 0 < Base.side d (c z.1) z.2 := by
  have hc : ∀ᶠ (z : Line α) in U.line, z.2 ≠ c z.1 := U.coordinate c
  obtain ⟨d,hd⟩ := Ultrafilter.eventually_exists_iff.mp (hc.mono fun _ h => side_exists h)
  cases d
  · have ht := U.interval (fun a => Iio (c a)) (fun _ => ordConnected_Iio) (hd.mono fun _ h => sub_pos.mp h)
    exact ⟨false,ht.mono fun _ h => sub_pos.mpr h⟩
  have ht := U.interval (fun a => Ioi (c a)) (fun _ => ordConnected_Ioi) (hd.mono fun _ h => sub_pos.mp h)
  exact ⟨true,ht.mono fun _ h => sub_pos.mpr h⟩

structure Clock (U : Generic α) where
  center : α → ℝ
  direction : Bool
  positive : ∀ᶠ z in U.base, 0 < Base.side direction (center z.1) z.2

namespace Clock
variable (C : Clock U)

def τ (z : Line α) := Base.side C.direction (C.center z.1) z.2
def value (t : Term α) (z : Line α) := t.eval z.1 (C.center z.1) (C.τ z)
def nearer (c : α → ℝ) := ∀ᶠ z in U.base, |z.2-C.center z.1| ≤ |z.2-c z.1|

theorem abs_eq : ∀ᶠ z in U.base, C.τ z = |z.2-C.center z.1| := C.positive.mono fun _ h => side_abs h

theorem expr (t : Term α) : Expr U (C.value t) :=
  (Expr.term U C.center t).congr (C.abs_eq.mono fun _ h => congrArg _ h.symm)

private theorem anchor_eq {t c b q : ℝ} (ht : 0 < t) (hc : 0 < c) (hb : 0 < b) (hq : q ≠ 0) :
    (b*t^q/c)^q⁻¹ = t/(c/b)^q⁻¹ := by
  rw [Real.div_rpow (by positivity) hc.le,Real.mul_rpow hb.le (by positivity),← Real.rpow_mul ht.le,
    mul_inv_cancel₀ hq,Real.rpow_one,Real.div_rpow hc.le hb.le]
  field_simp

theorem baseline {T : Term α} (hw : T.weight ≠ 0) {l : ℂ} (hl : l ≠ 0)
    (h : Tendsto (C.value T) U.line (𝓝 l)) :
    ∃ b : α → ℝ, (∀ᶠ z in U.base, 0 < b z.1) ∧ Tendsto (fun z => C.τ z/b z.1) U.line (𝓝 1) := by
  let q : ℝ := T.weight
  let c := fun p => ‖T.coefficient p (C.center p)‖
  let b := fun p => (‖l‖/c p)^q⁻¹
  have hp := norm_pos_iff.mpr hl
  have hh : ∀ᶠ (z : Line α) in U.line, 0 < c z.1 := by
    filter_upwards [h.eventually_ne hl] with z hz
    exact norm_pos_iff.mpr (left_ne_zero_of_mul hz)
  have hk : ∀ᶠ z in U.base, 0 < b z.1 := (U.parameter (q := fun p => 0 < c p) hh).mono
    fun _ h => Real.rpow_pos_of_pos (div_pos hp h) _
  refine ⟨b,hk,?_⟩
  have he : Tendsto (fun z => ‖C.value T z‖/‖l‖) U.line (𝓝 1) := by simpa [hp.ne'] using h.norm.div_const ‖l‖
  have hr := (Euler.analytic_power q⁻¹ zero_lt_one).continuousAt.tendsto.comp he
  simp only [Real.one_rpow] at hr
  refine hr.congr' ?_
  filter_upwards [hh,C.positive.filter_mono U.line_le] with z hc ht
  have ht : 0 < C.τ z := ht
  change (‖C.value T z‖/‖l‖)^q⁻¹ = _
  simp only [value,Term.eval,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos ht _)]
  exact anchor_eq ht hp hc (by exact_mod_cast hw)

def atBaseline (b : α → ℝ) (p : α) := C.center p+sign C.direction*b p

theorem anchor {b : α → ℝ} (hb : ∀ᶠ z in U.base, 0 < b z.1)
    (h : Tendsto (fun z => C.τ z/b z.1) U.line (𝓝 1)) :
    ∃ D : Clock U, D.center = C.atBaseline b ∧ D.nearer C.center := by
  obtain ⟨d,hd⟩ := U.direction (C.atBaseline b)
  refine ⟨⟨_,d,hd⟩,rfl,U.nearer _ _ ?_⟩
  have he := h.eventually (eventually_gt_nhds (show (1/2:ℝ) < 1 by norm_num))
  filter_upwards [hb.filter_mono U.line_le,C.abs_eq.filter_mono U.line_le,he] with z hb ht he
  have he' := (lt_div_iff₀ hb).mp he
  change |z.2-C.atBaseline b z.1| ≤ |z.2-C.center z.1|
  rw [← ht,abs_le]
  unfold atBaseline τ Base.side sign at *
  cases e : C.direction <;> simp [e] at he' ⊢ <;> constructor <;> linarith

end Clock
end Hilbert16.Interior.Scene
