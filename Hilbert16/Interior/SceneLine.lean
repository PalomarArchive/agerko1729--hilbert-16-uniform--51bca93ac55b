module

public import Hilbert16.Interior.SceneExchange

@[expose] public section

/-! # Residual state after an affine change in logarithmic coordinates -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Dulac

variable {d : ℕ} {U : Generic (RegularField d)} {t v : Reading d} {b : Bool}

def residual (t v : Reading d) (s h : RegularField d → ℝ) (x : Point (RegularField d)) :=
  v x-s x.1*t x-h x.1

variable (s h : RegularField d → ℝ) {x : Point (RegularField d)}

theorem Smooth.residual (ht : Smooth t x) (hv : Smooth v x) : Smooth (Scene.residual t v s h) x :=
  (hv.sub (ht.const_mul (s x.1))).sub_const (h x.1)

theorem speed_residual (ht : Smooth t x) (hv : Smooth v x) (w : Plane) :
    speed (residual t v s h) x w = speed v x w-s x.1*speed t x w :=
  speed_of_path (ht.residual s h hv) (((hv.deriv w).sub ((ht.deriv w).const_mul (s x.1))).sub_const (h x.1))

theorem Realized.residual (ht : Realized U t) (hv : Realized U v) : Realized U (Scene.residual t v s h) := by
  let a := fun y : Plane × Plane => y.1.2-y.2.1*y.1.1-y.2.2
  have ha (w) : AnalyticAt ℝ a w :=
    ((analyticAt_snd.comp analyticAt_fst).sub ((analyticAt_fst.comp analyticAt_snd).mul
      (analyticAt_fst.comp analyticAt_fst))).sub (analyticAt_snd.comp analyticAt_snd)
  have hc : Bridge.Formula univ a := (Bridge.Code.first.snd.sub (Bridge.Code.second.fst.mul Bridge.Code.first.fst)).sub Bridge.Code.second.snd
  exact ((ht.pair hv).pair (Realized.parameter U (fun p => (s p,h p)) )).map hc ha

theorem LocalFrame.residual (H : LocalFrame U t v b) (hs : ∀ᶠ x in U.tested, Smooth t x ∧ Smooth v x) :
    LocalFrame U t (Scene.residual t v s h) b := by
  refine ⟨H.clock,H.clock.residual s h H.state,H.vertical,H.inc,?_⟩
  filter_upwards [H.cross,hs] with x h' hs
  obtain ⟨w,h₁,h₂⟩ := h'
  exact ⟨w,h₁,by rw [speed_residual s h hs.1 hs.2,h₁,mul_zero,sub_zero]; exact h₂⟩

namespace Sheet
variable (A : Sheet U)

def slopeAt : ℚ := -A.l/A.k
def intercept (a : RegularField d) := -Real.log (A.B a)/A.k
def deviation := residual A.t A.v (fun _ => (A.slopeAt:ℝ)) A.intercept

theorem log_price (h : A.k ≠ 0) : ∀ᶠ x in U.tested, (A.k:ℝ)*A.deviation x = Real.log (A.price x) := by
  have hk : (A.k:ℝ) ≠ 0 := by exact_mod_cast h
  filter_upwards [A.positive] with x hx
  rw [price,Real.log_mul hx.ne' (Real.exp_ne_zero _),Real.log_exp]
  simp only [deviation,residual,slopeAt,intercept,Rat.cast_div,Rat.cast_neg]
  field_simp; ring

theorem price_eq (h : A.k ≠ 0) : ∀ᶠ x in U.tested, A.price x = Real.exp ((A.k:ℝ)*A.deviation x) := by
  filter_upwards [A.log_price h,A.price_pos] with x he hp
  rw [he,Real.exp_log hp]

theorem deviation_limit (h : A.k ≠ 0) {l : ℝ} (hl : 0 < l) (hp : Tendsto A.price U.tested (𝓝 l)) :
    Tendsto A.deviation U.tested (𝓝 (Real.log l/A.k)) := by
  have hk : (A.k:ℝ) ≠ 0 := by exact_mod_cast h
  refine (((Real.continuousAt_log hl.ne').tendsto.comp hp).div_const (A.k:ℝ)).congr' ?_
  filter_upwards [A.log_price h] with x he
  simp only [Function.comp_apply,← he,mul_div_cancel_left₀ _ hk]

end Sheet
end Hilbert16.Interior.Scene
