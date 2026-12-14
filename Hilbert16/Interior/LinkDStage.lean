module

public import Hilbert16.Interior.LinkPieces
public import Hilbert16.Interior.LinkDamping
public import Hilbert16.Interior.LinkModel
public import Hilbert16.Interior.LinkStable

@[expose] public section

/-! # The real damping equation on a normalized subinterval -/

noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Relax
variable {Q : Type} {n : ℕ} (B : Damped Q n)

def cut (u d : ℝ) (x : Coord Q n) : Coord Q n :=
  (x.1,B.layers.cut x.2.1 x.2.2 u d,d*x.2.2)

theorem motion {x : Point Q n} {z : ℝ → ℝ} (hb : B.weighted = false)
    (u d t : ℝ) (hd : HasDerivAt z (B.F (x.1,u+d*t,z (u+d*t))) (u+d*t)) :
    HasDerivAt (fun t => z (u+d*t))
      (-(d*x.1.2.2.2)*z (u+d*t) + force B (cut B u d (x.1.1,x.1.2.1,x.1.2.2.1),t,z (u+d*t))) t := by
  refine (hd.comp t (((hasDerivAt_id' t).const_mul d).const_add u)).congr_deriv ?_
  rw [velocity B hb]
  simp only [force,cut,Profile.val_cut]
  ring

theorem inside {u d : ℝ} (h₀ : u ∈ Time) (h₁ : u+d ∈ Time) (hd : 0 ≤ d) {t : ℝ} (ht : t ∈ Time) :
    u+d*t ∈ Time :=
  ⟨add_nonneg h₀.1 (mul_nonneg hd ht.1),
    (add_le_add_right (mul_le_of_le_one_right hd ht.2) u).trans h₁.2⟩

variable [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] {p : Q}

def L : Point Q n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap { toFun := fun x => x.1.2.2.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
def W : Point Q n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap { toFun := fun x => x.1.2.2.2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
def select (M : Point Q n →L[ℝ] ℝ) : Point Q n →L[ℝ] Coord Q n :=
  ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    (((ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp
      (ContinuousLinearMap.fst ℝ _ _))).prod M)

abbrev space (Q : Type) [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] (n : ℕ) :=
  Links.param (coordinates Q) n

abbrev StableLaw (p : Q) := Stable.Equation (space Q n) (force B) (p,0,0)

theorem stable (h : AnalyticAt ℝ B.f (p,0,0)) : Nonempty (StableLaw B p) := by
  apply Stable.equation
  intro t _
  let x : Coord Q n × Dulac.Plane := ((p,0,0),t,0)
  have vp : AnalyticAt ℝ (fun y : Coord Q n × Dulac.Plane => y.1.1) x := analyticAt_fst.comp analyticAt_fst
  have ht : AnalyticAt ℝ (fun y : Coord Q n × Dulac.Plane => y.1.2.2) x := analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)
  have hz : AnalyticAt ℝ (fun y : Coord Q n × Dulac.Plane => y.2.2) x := analyticAt_snd.comp analyticAt_snd
  have hv := B.layers.analytic_val (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst)) ht (analyticAt_fst.comp analyticAt_snd)
  refine ht.mul ((h.comp_of_eq (vp.prod (hv.prod hz)) ?_).sub
    (h.comp_of_eq (vp.prod (analyticAt_const.prod hz)) rfl))
  suffices B.layers.val 0 0 t = 0 by simp [x,this]
  ext; simp [Profile.val]

theorem stage (H : StableLaw B p) (hb : B.weighted = false) {x : Point Q n}
    (hv : x ∈ valid B.F) (hr : ∀ t ∈ Time, |solution B.F x t| ≤ H.ε) {d u : ℝ}
    (hd : 0 < d) (h₀ : u ∈ Time) (h₁ : u+d ∈ Time) (hW : H.D.far < d*W x)
    (hk : dist (cut B u d (select L x)) (p,0,0) ≤ H.ε) :
    H.D.endpt (↑(d*W x),(space Q n).toC (cut B u d (select L x)),↑(solution B.F x u)) =
      solution B.F x (u+d) := by
  have he := H.read hW hk (z := fun t => solution B.F x (u+d*t)) (fun t ht => by
    have hi := inside h₀ h₁ hd.le ht
    exact ⟨hr _ hi,motion B (x := x) hb u d t ((solves hv).2 _ hi).1⟩)
  simp only [mul_zero,add_zero,mul_one] at he
  exact he

end Hilbert16.Interior.Links.Relax

