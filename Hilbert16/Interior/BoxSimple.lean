module

public import Hilbert16.Interior.ClockComplete
public import Hilbert16.Interior.BoxCap

@[expose] public section

/-! # Real analytic lifts of limiting simple polynomial roots -/

noncomputable section
open Set Filter Metric
open scoped Topology ComplexConjugate
namespace Hilbert16.Interior.Scene
open Scalar

variable {α : Type} {U : Generic α} {m : ℕ}

def RealVector (a : Coeff m) := ∀ i, conj (a i) = a i

theorem RealVector.eval {a : Coeff m} (h : RealVector a) (z : ℂ) : conj (poly a z) = poly a (conj z) := by
  unfold RealVector at h
  simp only [poly,map_sum,map_mul,map_pow,h]

theorem simple {a : Line α → Coeff m} {b : Coeff m} {y : ℝ}
    (ha : ∀ i, Expr U (fun z => a z i)) (hr : ∀ᶠ z in U.line, RealVector (a z))
    (hb : Tendsto a U.line (𝓝 b)) (h₀ : poly b y = 0) (h₁ : deriv (poly b) y ≠ 0) :
    ∃ c : Line α → ℝ, Expr U (fun z => (c z:ℂ)) ∧ Tendsto c U.line (𝓝 y) ∧
      ∀ᶠ z in U.base, poly (a z) (c z) = 0 := by
  let f := fun w : Coeff m × ℂ => poly w.1 w.2
  have hd : 0 < ‖jet f 1 (b,(y:ℂ))‖ := by simpa [jet,iteratedDeriv_one,f] using norm_pos_iff.mpr h₁
  obtain ⟨R,hR⟩ := local_patch (analytic_poly (b,(y:ℂ))) h₀ (half_pos hd) (half_lt_self hd)
  have hS : (b,(y:ℂ)) ∈ closedBall R.center R.radius :=
    ball_subset_closedBall (ball_subset_ball (half_le_self R.positive.le) hR)
  have hp : b ∈ closedBall R.center.1 R.radius := by
    rw [mem_closedBall,Prod.dist_eq] at hS
    exact (le_max_left ..).trans hS
  have he : R.root b = (y:ℂ) := (R.graph _ hS).mp h₀
  let v : ScalarAt α := R.root ∘ a
  have hv : Tendsto v U.line (𝓝 (y:ℂ)) := by
    rw [← he]
    exact (R.analytic b hp).continuousAt.tendsto.comp hb
  have hw : Tendsto (fun z => conj (v z)) U.line (𝓝 (y:ℂ)) := by
    simpa only [Complex.conj_ofReal,Function.comp_def] using Complex.continuous_conj.continuousAt.tendsto.comp hv
  have hh : closedBall R.center R.radius ∈ 𝓝 (b,(y:ℂ)) :=
    mem_of_superset (isOpen_ball.mem_nhds hR) fun _ h =>
      ball_subset_closedBall (ball_subset_ball (half_le_self R.positive.le) h)
  have hk : ∀ᶠ z in U.line, poly (a z) (v z) = 0 ∧ (↑(v z).re:ℂ) = v z := by
    filter_upwards [(hb.prodMk_nhds hv).eventually hh,(hb.prodMk_nhds hw).eventually hh,hr] with z h h' hr
    have ht : poly (a z) (v z) = 0 := (R.graph _ h).mpr rfl
    have hc : poly (a z) (conj (v z)) = 0 := by rw [← hr.eval,ht,map_zero]
    have he : v z = conj (v z) := (R.graph _ h').mp hc
    refine ⟨ht,Complex.ext rfl ?_⟩
    have hi := congrArg Complex.im he
    simp only [Complex.conj_im] at hi
    simp only [Complex.ofReal_im]
    linarith
  have hn : b ≠ 0 := by
    intro h
    have he : poly b = fun _ => 0 := by ext; simp [poly,h]
    simp [he] at h₁
  obtain ⟨g,hg,hg',he⟩ := Expr.select_root ha (z := v ∘ project) (hb.eventually_ne hn)
    (show ∀ᶠ z in U.line, poly (a z) (v z) = 0 from hk.mono fun _ h => h.1)
  have he : g =ᶠ[U.line] v := he
  have ht : (fun z => ((g z).re:ℂ)) =ᶠ[U.line] g := by
    filter_upwards [hk,he] with z h he
    rw [he]
    exact h.2
  refine ⟨fun z => (g z).re,hg.real,Complex.continuous_re.continuousAt.tendsto.comp (hv.congr' he.symm),?_⟩
  filter_upwards [hg',hg.real.lift_eq hg ht] with z h he
  rw [he]
  exact h

end Hilbert16.Interior.Scene
