module

public import Hilbert16.Weierstrass
public import Mathlib.Analysis.Calculus.ImplicitContDiff

@[expose] public section

/-!
# Weierstrass division on real analytic germs

At a distinguished monic polynomial the linear operator
sending a remainder and a quotient to their recombination
is invertible on bounded sequences after scaling the variable.
-/

open Function Filter
open scoped Topology
noncomputable section
namespace Hilbert16.Weierstrass

abbrev Split (m : ℕ) := Coeffs m × B

def residual (m : ℕ) (z : Split m × Split m) : B :=
  multiply m (z.1.1,z.2.2) + combo m (basisVector 0) z.2.1 - z.1.2

theorem analytic_residual (m : ℕ) (z : Split m × Split m) : AnalyticAt ℝ (residual m) z :=
  (((analyticAt_multiply m _).comp
      ((analyticAt_fst.comp analyticAt_fst).prod (analyticAt_snd.comp analyticAt_snd))).add
    (((combo m (basisVector 0)).analyticAt _).comp (analyticAt_fst.comp analyticAt_snd))).sub
    (analyticAt_snd.comp analyticAt_fst)

theorem invert_residual (m : ℕ) (b : B) :
    ∃ g : Split m → Split m, AnalyticAt ℝ g (0,b) ∧
      ∀ᶠ z in 𝓝 (0,b), residual m (z,g z) = 0 := by
  let d := differential m (basisVector 0)
  have hd : Bijective d := differential_bijective _ _ (by simp)
  obtain ⟨w,hw⟩ := hd.2 b
  let p : Split m := (0,b)
  have he (x : Split m) : residual m (p,x) = d x - b := by
    unfold residual
    rw [show p.1 = 0 from rfl,multiply_zero]
    rfl
  have ha := analytic_residual m (p,w)
  have hi : ((fderiv ℝ (residual m) (p,w)).comp
      (ContinuousLinearMap.inr ℝ (Split m) (Split m))).IsInvertible := by
    have hf : fderiv ℝ (fun x => residual m (p,x)) w =
        (fderiv ℝ (residual m) (p,w)).comp (ContinuousLinearMap.inr ℝ (Split m) (Split m)) :=
      (ha.differentiableAt.hasFDerivAt.comp w (hasFDerivAt_prodMk_right p _)).fderiv
    rw [← hf,funext he,(d.hasFDerivAt.sub_const b).fderiv]
    exact ⟨ContinuousLinearEquiv.ofBijective d
      (LinearMap.ker_eq_bot.mpr hd.1) (LinearMap.range_eq_top.mpr hd.2),rfl⟩
  have hc : ContDiffAt ℝ ⊤ (residual m) (p,w) := ha.contDiffAt
  refine ⟨_,(hc.contDiffAt_implicitFunction top_ne_bot hi).analyticAt,?_⟩
  simpa only [he,hw,sub_self] using hc.eventually_apply_implicitFunction top_ne_bot hi

def tailPoly {m : ℕ} (c : Coeffs m) (t : ℝ) := ∑ i, c i*t^i.val

def distinguished {m : ℕ} (c : Coeffs m) (t : ℝ) := t^m + tailPoly c t

theorem eval_residual (m : ℕ) (z w : Split m) (h : residual m (z,w) = 0) (t : ℝ)
    (ht : ∀ n b, ev t (shift n b) = t^n * ev t b) (h₀ : ev t (basisVector 0) = 1) :
    ev t z.2 = distinguished z.1 t * ev t w.2 + tailPoly w.1 t := by
  have he : z.2 = multiply m (z.1,w.2) + combo m (basisVector 0) w.1 := (sub_eq_zero.mp h).symm
  rw [he,combo_apply]
  simp [multiply,distinguished,tailPoly,ht,h₀,map_sum,add_mul,Finset.sum_mul,mul_assoc]

theorem scale_tail {m : ℕ} (r : ℝ) (hr : r ≠ 0) (c : Coeffs m) (t : ℝ) :
    distinguished (fun i => c i * r^i.val/r^m) (t/r) = distinguished c t / r^m := by
  unfold distinguished tailPoly
  rw [div_pow,add_div,div_eq_mul_inv (∑ _, _) _,Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [div_pow]
  field_simp

theorem unscale_tail {m : ℕ} (r : ℝ) (c : Coeffs m) (t : ℝ) :
    tailPoly c (t/r) = tailPoly (fun i => c i / r^i.val) t := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [div_pow]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : E}

theorem divide {m : ℕ} {c : E → Coeffs m} (hc : AnalyticAt ℝ c a) (hc' : c a = 0)
    {f : E × ℝ → ℝ} (hf : AnalyticAt ℝ f (a,0)) :
    ∃ (d : E → Coeffs m) (u : E × ℝ → ℝ), AnalyticAt ℝ d a ∧ AnalyticAt ℝ u (a,0) ∧
      ∀ᶠ z in 𝓝 (a,0), f z = distinguished (c z.1) z.2 * u z + tailPoly (d z.1) z.2 := by
  obtain ⟨r,b,hr,hb,he⟩ := exists_lift hf
  let c' := fun x i => c x i * r^i.val / r^m
  have hca : AnalyticAt ℝ c' a := AnalyticAt.pi fun i =>
    (((analyticAt_pi_iff.mp hc i).mul analyticAt_const).div_const)
  have hc₀ : c' a = 0 := by ext; simp [c',hc']
  obtain ⟨F,hF,h⟩ := invert_residual m (b a)
  let w := fun x => (c' x,b x)
  let v := F ∘ w
  have hw : AnalyticAt ℝ w a := hca.prod hb
  have hw₀ : w a = (0,b a) := by simp [w,hc₀]
  have hv : AnalyticAt ℝ v a := hF.comp_of_eq hw hw₀
  let d := fun x i => (v x).1 i / r^i.val
  let u := fun z : E × ℝ => ev (z.2/r) (v z.1).2 / r^m
  have hd : AnalyticAt ℝ d a := AnalyticAt.pi fun i =>
    (analyticAt_pi_iff.mp (analyticAt_fst.comp hv) i).div_const
  have ht : AnalyticAt ℝ (fun z : E × ℝ => z.2/r) (a,0) := analyticAt_snd.div_const
  have hg : AnalyticAt ℝ (fun z : E × ℝ => (v z.1).2) (a,0) :=
    (analyticAt_snd.comp hv).comp_of_eq analyticAt_fst rfl
  have hu : AnalyticAt ℝ u (a,0) :=
    ((analyticAt_ev (v a).2).comp_of_eq (ht.prod hg) (by simp)).div_const
  refine ⟨d,u,hd,hu,?_⟩
  have ht' : Tendsto (fun z : E × ℝ => z.2/r) (𝓝 (a,0)) (𝓝 0) := by simpa using ht.continuousAt.tendsto
  have hw' : Tendsto (fun z : E × ℝ => w z.1) (𝓝 (a,0)) (𝓝 (0,b a)) := by
    rw [← hw₀]
    exact hw.continuousAt.tendsto.comp continuousAt_fst.tendsto
  filter_upwards [he,ht'.eventually eventually_ev,hw'.eventually h] with z he ht hw
  have hz := eval_residual m (w z.1) (v z.1) hw (z.2/r) ht.1 (by simp [ht.2])
  change ev (z.2/r) (b z.1) = distinguished (c' z.1) (z.2/r) * ev (z.2/r) (v z.1).2 +
    tailPoly (v z.1).1 (z.2/r) at hz
  rw [he,hz,show distinguished (c' z.1) (z.2/r) = distinguished (c z.1) z.2 / r^m from
    scale_tail _ hr.ne' _ _,unscale_tail,div_mul_eq_mul_div,mul_div_assoc]

theorem divide_germ {g : E × ℝ → ℝ} (hg : AnalyticAt ℝ g (a,0))
    (hord : ¬ (fun t : ℝ => g (a,t)) =ᶠ[𝓝 0] 0) :
    ∃ m : ℕ, ∀ f : E × ℝ → ℝ, AnalyticAt ℝ f (a,0) →
      ∃ (d : E → Coeffs m) (u : E × ℝ → ℝ), AnalyticAt ℝ d a ∧ AnalyticAt ℝ u (a,0) ∧
        ∀ᶠ z in 𝓝 (a,0), f z = g z * u z + tailPoly (d z.1) z.2 := by
  obtain ⟨m,c,v,hc,hc',hv,hv',he⟩ := exists_weierstrass hg hord
  refine ⟨m,fun f hf => ?_⟩
  obtain ⟨d,u,hd,hu,he'⟩ := divide hc hc' hf
  refine ⟨d,u/v,hd,hu.div hv hv',?_⟩
  filter_upwards [he,he',hv.continuousAt.eventually_ne hv'] with z hz hz' hn
  change g z = distinguished (c z.1) z.2 * v z at hz
  rw [hz,hz',Pi.div_apply,mul_assoc,mul_div_cancel₀ _ hn]

end Hilbert16.Weierstrass
