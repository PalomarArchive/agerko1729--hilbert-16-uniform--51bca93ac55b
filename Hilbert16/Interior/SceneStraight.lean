module

public import Hilbert16.Interior.SceneSpeed
public import Hilbert16.Interior.SceneDamp

@[expose] public section

/-! # Differential of the moving-root and corrected-clock transformation -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene.Damping
open Diagonal Dulac

variable {α Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {n : ℕ}
  {r : Fin n → ℚ} {l : ℚ} {f : Space Q n × ℝ → ℝ} {p : Q} {y : ℝ}
  (D : Root.Normal r l f p y) (e : Bool) (a : α → Space Q n) (t z : Point α → ℝ)

def arg (r : Fin n → ℚ) (a : α → Space Q n) (t : Point α → ℝ) (x : Point α) := monomials r (a x.1) (t x)
def time (x : Point α) := clock D e (a x.1) (t x)
def state (x : Point α) := D.root.ψ (arg r a t x,z x)

variable {a t z} {x : Point α} {v : Plane}

theorem dt (ht : Smooth t x) (h : D.clock.At (arg r a t x)) :
    speed (time D e a t) x v = sign e*D.clock.rate (arg r a t x)*speed t x v :=
  ht.change (f := fun u => clock D e (a u)) ((D.clock.time_deriv h).const_mul (sign e))

theorem dz (ht : Smooth t x) (hz : Smooth z x) (h : D.At (arg r a t x,z x)) :
    speed (state D a t z) x v =
      fderiv ℝ D.root.ψ (arg r a t x,z x) (speed t x v • vector r (arg r a t x),speed z x v) :=
  ht.move (f := fun u => monomials r (a u)) hz (monomial_deriv r (a x.1) (t x)) h.analytic.differentiableAt

theorem cross (ht : Smooth t x) (hz : Smooth z x) (h : D.At (arg r a t x,z x))
    (hv : transverse t z x) (ha : fderiv ℝ D.root.ψ (arg r a t x,z x) (0,1) ≠ 0) :
    transverse (time D e a t) (state D a t z) x := by
  obtain ⟨v,hv,hu⟩ := hv
  refine ⟨v,by rw [dt D e ht h.regular,hv,mul_zero],?_⟩
  rw [dz D ht hz h,hv,zero_smul,
    show (0,speed z x v) = speed z x v • ((0,1):Space Q n × ℝ) by ext <;> simp,
    map_smul,smul_eq_mul]
  exact mul_ne_zero hu ha

theorem relation (ht : Smooth t x) (hz : Smooth z x) (h : D.At (arg r a t x,z x))
    (b : ℝ) (he : speed z x v = b*f (arg r a t x,z x)*speed t x v) :
    speed (state D a t z) x v = sign e*(b*D.clock.unit (arg r a t x)*state D a t z x +
      D.coupled (warp r D.clock.g (arg r a t x),state D a t z x))*speed (time D e a t) x v := by
  let w := arg r a t x
  have hh : (speed t x v • vector r w,speed z x v) = speed t x v • (vector r w,b*f (w,z x)) :=
    Prod.ext rfl (he.trans (mul_comm ..))
  rw [dt D e ht h.regular,dz D ht hz h,hh,map_smul,smul_eq_mul,h.velocity b]
  simp only [state,Root.Normal.coordinates]
  cases e <;> simp [sign] <;> ring

variable {U : Generic α} [FiniteDimensional ℝ Q]

theorem formula_monomials (r : Fin n → ℚ) :
    Bridge.Formula univ (fun w : Space Q n × ℝ => monomials r w.1 w.2) :=
  Bridge.Code.first.fst.pair (Bridge.Code.pi fun i =>
    (Bridge.Code.first.snd.proj i).mul ((Bridge.Code.const _).mul .second).exp)

theorem represent_arg (ht : Realized U t) : Realized U (arg r a t) := by
  let f := fun w : Space Q n × ℝ => monomials r w.1 w.2
  have hf (w) : AnalyticAt ℝ f w := by
    refine (analyticAt_fst.comp analyticAt_fst).prod (AnalyticAt.pi fun i => ?_)
    let h := (ContinuousLinearMap.proj i : Amplitudes n →L[ℝ] ℝ)
    exact ((h.analyticAt _).comp (analyticAt_snd.comp analyticAt_fst)).mul
      (analyticAt_const.mul analyticAt_snd).rexp'
  exact ((Realized.parameter U a).pair ht).map (formula_monomials r) hf

theorem represent_time (ht : Realized U t) (hl : Tendsto (arg r a t) U.tested (𝓝 (p,0))) :
    Realized U (time D e a t) :=
  (ht.pair ((represent_arg ht).compact hl D.clock.analytic_g)).map
    (v := fun w : ℝ × ℝ => sign e*(w.1+w.2)) ((Bridge.Code.const _).mul (Bridge.Code.first.add .second))
    fun _ => analyticAt_const.mul (analyticAt_fst.add analyticAt_snd)

theorem represent_state (ht : Realized U t) (hz : Realized U z)
    (hl : Tendsto (arg r a t) U.tested (𝓝 (p,0))) (hs : Tendsto z U.tested (𝓝 y)) :
    Realized U (state D a t z) :=
  ((represent_arg ht).pair hz).compact (hl.prodMk_nhds hs) D.root.hψ

end Hilbert16.Interior.Scene.Damping
