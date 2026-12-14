module

public import Hilbert16.Interior.Reclock

@[expose] public section

/-!
# The two clock corrections of Construction 12.24(c)

Write the shift of logarithmic time as g = log h.
Using H restricted to zero profiles in the implicit
equation gives both corrections with the same solve.
At weight zero this subtracts the profile-independent
gauge and divides by the invariant R.
-/

namespace Hilbert16.Interior.Diagonal

open Set Filter Function
open scoped Topology

noncomputable section

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ}
  (r : Fin n → ℚ) (l : ℚ) {b : Space P n → ℝ} {p : P}

def zeroProfiles (x : Space P n) : Space P n := (x.1,0)

def divisor (H R g : Space P n → ℝ) (w : Space P n) :=
  (l:ℝ)*H (zeroProfiles w)*Real.exp ((l:ℝ)*g w)+R w

structure Correction (b : Space P n → ℝ) (p : P) where
  H : Space P n → ℝ
  R : Space P n → ℝ
  g : Space P n → ℝ
  inv : Space P n → Space P n
  analytic_H : AnalyticAt ℝ H (p,0)
  analytic_R : AnalyticAt ℝ R (p,0)
  analytic_g : AnalyticAt ℝ g (p,0)
  analytic_inv : AnalyticAt ℝ inv (p,0)
  normalized : ∀ᶠ a in 𝓝 p, g (a,0) = 0
  anchor : inv (p,0) = (p,0)
  left : ∀ᶠ w in 𝓝 (p,0), inv (warp r g w) = w
  right : ∀ᶠ w in 𝓝 (p,0), warp r g (inv w) = w
  split : ∀ᶠ w in 𝓝 (p,0), b w = (l:ℝ)*H w + lie r H w + R w ∧
    (l:ℝ)*R w + lie r R w = 0
  solve : ∀ᶠ w in 𝓝 (p,0), H w = H (zeroProfiles w)*Real.exp ((l:ℝ)*g w) + R w*g w
  units : ∀ᶠ w in 𝓝 (p,0), divisor l H R g w ≠ 0 ∧
    1 + lie r g w = b w / divisor l H R g w ∧ 0 < 1 + lie r g w

theorem differentiate {H R g : Space P n → ℝ} {w : Space P n}
    (hH : AnalyticAt ℝ H (zeroProfiles w)) (hR : AnalyticAt ℝ R w) (hg : AnalyticAt ℝ g w)
    (he : ∀ᶠ v in 𝓝 w, H v = H (zeroProfiles v)*Real.exp ((l:ℝ)*g v) + R v*g v) :
    lie r H w = divisor l H R g w * lie r g w + lie r R w * g w := by
  let L : Space P n →L[ℝ] Space P n := (ContinuousLinearMap.fst ℝ _ _).prod 0
  have h₀ := hH.differentiableAt.hasFDerivAt.comp w L.hasFDerivAt
  have h₁ := hR.differentiableAt.hasFDerivAt
  have h₂ := hg.differentiableAt.hasFDerivAt
  have h₃ := (h₀.mul (h₂.const_mul (l:ℝ)).exp).add (h₁.mul h₂)
  have h₄ := (h₃.congr_of_eventuallyEq he).fderiv
  have hzero : L (vector r w) = 0 := rfl
  unfold lie
  rw [h₄]
  simp only [add_apply,smul_apply,ContinuousLinearMap.comp_apply,hzero,map_zero,smul_eq_mul,comp_apply]
  unfold divisor
  ring

theorem correction [CompleteSpace P] (hb : AnalyticAt ℝ b (p,0)) (hne : b (p,0) ≠ 0) :
    Nonempty (Correction r l b p) := by
  obtain ⟨H,R,hH,hR,_,he⟩ := rational r l hb
  let w : Space P n := (p,0)
  have hw : b w = (l:ℝ)*H w + R w := by simpa [lie] using he.self_of_nhds.1
  have hm : (l:ℝ)*H w + R w ≠ 0 := hw ▸ hne
  let F := fun y : Space P n × ℝ =>
    H (zeroProfiles y.1)*Real.exp ((l:ℝ)*y.2) + R y.1*y.2 - H y.1
  have hZ : AnalyticAt ℝ zeroProfiles w := analyticAt_fst.prod analyticAt_const
  have h₀ := hH.comp_of_eq hZ rfl
  have ha : AnalyticAt ℝ F (w,0) :=
    (((h₀.comp_of_eq analyticAt_fst rfl).mul (analyticAt_const.mul analyticAt_snd).rexp').add
      ((hR.comp_of_eq analyticAt_fst rfl).mul analyticAt_snd)).sub (hH.comp_of_eq analyticAt_fst rfl)
  have hz (a : P) : F ((a,0),0) = 0 := by simp [F,zeroProfiles]
  have hd : HasDerivAt (fun s => F (w,s)) ((l:ℝ)*H w + R w) 0 := by
    have h := hasDerivAt_id' (0:ℝ)
    refine (((((h.const_mul (l:ℝ)).exp.const_mul (H w)).add (h.const_mul (R w))).sub_const (H w)).congr_deriv ?_)
    simp [mul_comm]
  obtain ⟨g,hg₀,hg,hsol,hi⟩ := Dulac.analytic_event ha (hd.deriv.symm ▸ hm)
  have hsolve : ∀ᶠ x in 𝓝 w, H x = H (zeroProfiles x)*Real.exp ((l:ℝ)*g x) + R x*g x := by
    filter_upwards [hsol] with x hx
    exact (sub_eq_zero.mp (hx.trans (hz p))).symm
  have hnorm : ∀ᶠ a in 𝓝 p, g (a,0) = 0 := by
    have ht : Tendsto (fun a => ((a,0),0)) (𝓝 p) (𝓝 (w,(0:ℝ))) :=
      (continuousAt_id.prodMk continuousAt_const).prodMk continuousAt_const
    exact (ht.eventually hi).mono fun a h => h.mp ((hz a).trans (hz p).symm)
  obtain ⟨v,hv,hv₀,hv₁,hv₂⟩ := inverse_warp r hg hg₀
  refine ⟨⟨H,R,g,v,hH,hR,hg,hv,hnorm,hv₀,hv₁,hv₂,he,hsolve,?_⟩⟩
  let A := divisor l H R g
  have hA : AnalyticAt ℝ A w := ((analyticAt_const.mul h₀).mul (analyticAt_const.mul hg).rexp').add hR
  have hA₀ : A w = b w := by simp [A,divisor,zeroProfiles,hg₀,hw,w]
  have hn : A w ≠ 0 := hA₀.symm ▸ hne
  have hp : 0 < b w/A w := by rw [hA₀,div_self hne]; exact zero_lt_one
  have hpos : ∀ᶠ x in 𝓝 w, 0 < b x / A x := (hb.div hA hn).continuousAt (Ioi_mem_nhds hp)
  filter_upwards [he,hsolve.eventually_nhds,hA.continuousAt.eventually_ne hn,hpos,
    hZ.continuousAt.eventually hH.eventually_analyticAt,hR.eventually_analyticAt,hg.eventually_analyticAt]
    with x hx hs hn' hp' hh hr ht
  have hk := differentiate r l hh hr ht hs
  have hu : 1 + lie r g x = b x / A x := by
    rw [eq_div_iff hn',hx.1,hk,hs.self_of_nhds]
    unfold A divisor
    linear_combination -g x * hx.2
  exact ⟨hn',hu,hu.symm ▸ hp'⟩

end
end Hilbert16.Interior.Diagonal
