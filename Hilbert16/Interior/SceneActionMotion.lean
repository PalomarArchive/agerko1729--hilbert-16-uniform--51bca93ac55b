module

public import Hilbert16.Interior.SceneActionRoot

@[expose] public section

/-! # Exact pushforward to the large-action damping rule -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene.ActionRoot
open Dulac Diagonal

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {n d : ℕ}
    {r : Fin n → ℚ} {l : ℚ} {f : Space Q n × ℝ → ℝ} {p : Q} {y : ℝ}
    (D : Root.Normal r l f p y) {U : Generic (RegularField d)}
    {a : RegularField d → Space Q n} {B : RegularField d → ℝ}
    {t z : Reading d} {b : Bool} (A : Action.Data D.clock U a B t) (hr : ∀ i, r i ≠ 0)

def force (w : KernelArg Q n) := (l:ℝ)⁻¹*D.coupled ((w.1,w.2.1),w.2.2)
def model := box (weights D A) (weight_ne D A hr) 0 (force D)
def param (u : RegularField d) : Box.Params Q n := ((initial D A u).1,(initial D A u).2,A.γ u)

theorem analytic_force : AnalyticAt ℝ (force D) (p,0,0) := analyticAt_const.mul
  (D.analytic_coupled.comp_of_eq ((analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)).prod
    (analyticAt_snd.comp analyticAt_snd)) rfl)

theorem input (x : Point (RegularField d)) :
    (model D A hr).X (param D A x.1) (clock D A x) = (warp r D.clock.g (Damping.arg r a t x)).2 := by
  rw [model,param,box_X,profiles]

theorem velocity {x : Point (RegularField d)} {s : ℝ} (hp : 0 < A.k x.1)
    (hu : Action.gain l B t x*D.clock.unit (Damping.arg r a t x) = (l:ℝ)*sign A.e*(A.w x+A.γ x.1))
    (hz : D.coupled (((a x.1).1,0),s) = 0) :
    Additive.velocity (!A.e) (model D A hr) (param D A x.1) (clock D A x) s*(sign (!A.e)*(l:ℝ)) =
      Action.gain l B t x*D.clock.unit (Damping.arg r a t x)*s +
        D.coupled (warp r D.clock.g (Damping.arg r a t x),s) := by
  let u := warp r D.clock.g (Damping.arg r a t x)
  have he : ((a x.1).1,u.2) = u := rfl
  have hl : (l:ℝ) ≠ 0 := by exact_mod_cast A.active
  rw [Additive.velocity,input,action D A hp,hu]
  change (Additive.slope (!A.e) 1 * ((l:ℝ)⁻¹*D.coupled (((a x.1).1,u.2),s)-
    (l:ℝ)⁻¹*D.coupled (((a x.1).1,0),s))-(A.w x+A.γ x.1)*s)*(sign (!A.e)*(l:ℝ)) = _ + D.coupled (u,s)
  rw [he,hz]
  cases A.e <;> simp only [Additive.slope,sign,Bool.not_false,Bool.not_true,
    Bool.false_eq_true,↓reduceIte] <;> field_simp <;> ring

theorem motion (hs : Tendsto z U.tested (𝓝 y)) (ht : ∀ᶠ x in U.tested, Smooth t x ∧ Smooth z x)
    (he : ∀ᶠ x in U.tested, speed z x (x.1.V x.2) =
      Action.gain l B t x*f (Damping.arg r a t x,z x)*speed t x (x.1.V x.2)) :
    ∀ᶠ x in U.tested, speed (Damping.state D a t z) x (x.1.V x.2) =
      Additive.velocity (!A.e) (model D A hr) (param D A x.1) (clock D A x) (Damping.state D a t z x)*
        speed (clock D A) x (x.1.V x.2) := by
  filter_upwards [ht,he,(A.point.prodMk_nhds hs).eventually D.near,A.positive,A.unit,
    A.point.fst_nhds.eventually D.zero] with x ht he h hp hu hz
  rw [Damping.relation D true ht.1 ht.2 h _ he,Damping.dt D true ht.1 h.regular,dt D A ht.1 h.regular,
    ← velocity D A hr hp hu (hz _ 0).2]
  simp only [sign,↓reduceIte,one_mul,mul_assoc]

theorem limit (hs : Tendsto z U.tested (𝓝 y)) :
    Tendsto (argument (model D A hr) (param D A) (clock D A) (Damping.state D a t z)) U.tested (𝓝 (p,0,0)) := by
  have ht := D.root.hψ.continuousAt.tendsto.comp (A.point.prodMk_nhds hs)
  rw [change_anchor] at ht
  have hw := (analytic_warp r D.clock.analytic_g).continuousAt.tendsto.comp A.point
  rw [warp_zero] at hw
  refine (hw.fst_nhds.prodMk_nhds (hw.snd_nhds.prodMk_nhds ht)).congr' (.of_forall fun x => ?_)
  exact Prod.ext rfl (Prod.ext (input D A hr x).symm rfl)

end Hilbert16.Interior.Scene.ActionRoot

