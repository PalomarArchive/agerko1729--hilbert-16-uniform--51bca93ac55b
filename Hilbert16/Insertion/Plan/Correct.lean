module

public import Hilbert16.Insertion.Plan.Near
public import Hilbert16.Insertion.Plan.Project

@[expose] public section

/-! Partial Newton correction fixes the prescribed original input and solves only the
retained rows. The full residual stays negligible through the correction. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace View
variable {Z : Vertex K} {σ : ℕ → ℕ} {T : Y.fields} {A : Z.fields} {J N : HitFloor}
  {g : Y.points → X.points} {q : Z.points → Y.points}
  {u : View B S X L U} {v : View B S Y J T} {w : View B S Z N A}
  {hb : Core B.box.ranges B.graph.state} {hs : ∀ f ∈ S, Core B.box.ranges f}

namespace Surface
variable {s : u.Surface} {t : v.Surface} {r : w.Surface}
variable {a : RowSplit s.E} {x : ℕ → u.W.Inputs}
    (h : s.Regular a) (he : Horizontal L x (u.p ∘ X.box.atHit))
include h he

theorem Regular.directions :
    ∃ j : ℕ → a.Exact →L[ℝ] u.W.Inputs,L.Moderate j ∧ ∀ᶠ i in atTop,
      (∀ z,u.W.original (j i z) = 0) ∧
        (fderiv ℝ (a.keep ∘ s.F) (x i)).comp (j i) = ContinuousLinearMap.id ℝ a.Exact := by
  obtain ⟨J,hJ,h⟩ := h.near he
  let j := fun i => (J i).comp (ContinuousLinearMap.inr ℝ B.points a.Exact)
  have hx := he.goes (u.goes.comp X.box.hits)
  refine ⟨j,Floor.moderate_operator (fun z => hJ.apply (Floor.moderate_const (0,z))),?_⟩
  filter_upwards [h,hx.eventually s.core.analytic] with i hi ht
  rw [fderiv_comp _ a.keep.differentiableAt ht.differentiableAt,a.keep.fderiv]
  have hz (z : a.Exact) := hi.2 (0,z)
  exact ⟨fun z => congrArg Prod.fst (hz z),ContinuousLinearMap.ext (fun z => congrArg Prod.snd (hz z))⟩

theorem Regular.correct {ι : Type*} {l : Filter ι} {σ : ι → ℕ} (hi : Tendsto σ l atTop)
    {g : ι → u.W.Inputs → s.E} (hg : u.W.Approaches (L.pull hi) (x ∘ σ) s.F g) :
    ∃ p : ι → u.W.Inputs,(L.pull hi).Negligible (fun i => p i - u.p (X.box.atHit (σ i))) ∧
      (L.pull hi).Negligible (fun i => g i (p i)) ∧ ∀ᶠ i in l,
        u.W.original (p i) = u.W.original (x (σ i)) ∧ a.keep (g i (p i)) = 0 := by
  obtain ⟨j,hj,hj'⟩ := h.directions he
  have hx := (he.goes (u.goes.comp X.box.hits)).comp hi
  obtain ⟨p,hp,hz⟩ := u.W.correct (s.core.map a.keep) hx (hj.pull hi) (hi.eventually hj')
    (hg.project hx s.core a.keep)
  refine ⟨p,?_,hg.remain hx s.core hp (hz.mono fun _ h => h.1),hz⟩
  exact (hp.add (he.error.pull hi)).congr (.of_forall fun _ => sub_add_sub_cancel ..)

end Surface
end View
end Hilbert16.Insertion
