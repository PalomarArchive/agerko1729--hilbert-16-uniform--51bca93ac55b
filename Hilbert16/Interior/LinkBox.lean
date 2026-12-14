module

public import Hilbert16.Interior.LinkEquation
public import Hilbert16.Interior.LinkGaugeFlow

@[expose] public section

/-! # The independent long box transfer as a pure layer after a background flow -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Interior.Links.Normal
open Transfer
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {n : ℕ} (B : Box Q n) {p : Q}

abbrev Base (Q : Type) := Q × ℝ × ℝ

def E : Profile (n+1) :=
  ⟨Fin.cons B.start B.layers.endAt,Fin.cons B.lam B.layers.r,Fin.cases B.pos B.layers.positive⟩

omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
theorem listed (h : Bridge.ordinary B) : Bridge.listed (E B) := Fin.cases h.2 h.1

def key (x : Model.Point Q n) : Param (Base Q) (n+1) :=
  ((x.1.1,Model.slots 1 x,Model.slots 3 x),Fin.cons (Model.slots 2 x) x.1.2.1,x.2)

def base (u : Q × ℝ) := if B.weighted then 0 else B.f (u.1,0,u.2)

theorem analytic_base (h : AnalyticAt ℝ B.f (p,0,0)) : AnalyticAt ℝ (base B) (p,0) := by
  unfold base
  split
  · exact analyticAt_const
  exact h.comp_of_eq (analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd)) rfl

def site (u : Phase (Base Q) (n+1)) : Site Q := ((u.1.1.1,u.1.1.2.1*u.1.2),u.2.2)
def coeff (u : Phase (Base Q) (n+1)) := if B.weighted then u.2.1 0 else u.1.1.2.2

variable (H : Gauge (base B) p)

def residual (u : Phase (Base Q) (n+1)) :=
  coeff B u * B.f (u.1.1.1,Fin.tail u.2.1,H.φ (site u)) / H.jac (site u)

theorem analytic (h : AnalyticAt ℝ B.f (p,0,0)) (t : ℝ) :
    AnalyticAt ℝ (residual B H) (((p,0,0),t),0,0) := by
  let x : Phase (Base Q) (n+1) := (((p,0,0),t),0,0)
  have hp : AnalyticAt ℝ (fun u : Phase (Base Q) (n+1) => u.1.1) x := analyticAt_fst.comp analyticAt_fst
  have ha : AnalyticAt ℝ (fun u : Phase (Base Q) (n+1) => u.2.1) x := analyticAt_fst.comp analyticAt_snd
  have hs : AnalyticAt ℝ site x := ((analyticAt_fst.comp hp).prod
    ((analyticAt_fst.comp (analyticAt_snd.comp hp)).mul (analyticAt_snd.comp analyticAt_fst))).prod
      (analyticAt_snd.comp analyticAt_snd)
  have hc : AnalyticAt ℝ (coeff B) x := by
    unfold coeff
    split
    · exact analyticAt_pi_iff.mp ha 0
    exact analyticAt_snd.comp (analyticAt_snd.comp hp)
  have he : site x = ((p,0),0) := by simp [site,x]
  have hm : AnalyticAt ℝ (fun u : Phase (Base Q) (n+1) => Fin.tail u.2.1) x :=
    AnalyticAt.pi (fun i => analyticAt_pi_iff.mp ha i.succ)
  have hz : H.φ (site x) = 0 := by rw [he]; exact H.start.self_of_nhds.1
  exact (hc.mul (h.comp_of_eq ((analyticAt_fst.comp hp).prod (hm.prod (H.forward.comp_of_eq hs he)))
    (Prod.ext rfl (Prod.ext rfl hz)))).div (H.analytic_jac.comp_of_eq hs he) (by
      change H.jac (site x) ≠ 0; rw [he,H.initial_jac]; exact one_ne_zero)

theorem equation (x : Model.Point Q n) (t z : ℝ) (h : H.Good ((x.1.1,Model.slots 1 x*t),z)) :
    let v := H.χ ((x.1.1,Model.slots 1 x*t),z)
    (B.model true).field (x.1,t,z) = Model.slots 1 x*base B (x.1.1,z) +
      pure (E B) (residual B H) (Model.slots 0 x) (key x) t v * H.jac ((x.1.1,Model.slots 1 x*t),v) := by
  let a := (E B).val (key x).2.1 (Model.slots 0 x) t
  have ha : a 0 = Model.slots 2 x*layer B.start B.lam (Model.slots 0 x) t := rfl
  have hb : Fin.tail a = B.layers.val x.1.2.1 (Model.slots 0 x) t := rfl
  have hc : Fin.tail (0 : Amplitudes (n+1)) = 0 := rfl
  dsimp only [pure,residual,site,coeff]
  change _ = _ + _ * (((if B.weighted then a 0 else Model.slots 3 x) *
      B.f (x.1.1,Fin.tail a,H.φ _) / H.jac _) - ((if B.weighted then 0 else Model.slots 3 x) *
      B.f (x.1.1,Fin.tail (0:Amplitudes (n+1)),H.φ _) / H.jac _)) * H.jac _
  simp only [key,h.right.self_of_nhds,ha,hb,hc]
  rw [← sub_div,mul_assoc,div_mul_cancel₀ _ h.active]
  cases e : B.weighted <;> simp [Box.model,base,Model.field,Model.tensor,Model.reset,Model.slots,Box.drop,e] <;> ring

end Hilbert16.Interior.Links.Normal

