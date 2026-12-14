module

public import Hilbert16.Insertion.CarryTower
public import Hilbert16.Insertion.ParamBlock
public import Hilbert16.Insertion.Unscaled

@[expose] public section

/-! Identify the independent variables of a moved workspace
with those of a good enlarged graph. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Workspace
open Elimination Box Flags
variable {K : GraphRules} {B : Vertex K} {α : Type} {D : System α} (W : Workspace B D)
  {p : ℕ → W.Inputs} {σ : ℕ → ℕ} {hs : StrictMono σ}
  (T : W.slots.Transport (I := B.system.original) K W.widths (B.graph.sub σ hs) (W.physical ∘ p))
  (A : AddParams T.H T.good (fun i => (p (T.σ i)).2.2.2))

def stateEquiv : A.box.Y ≃L[ℝ] W.Ord :=
  A.split.trans ((T.proj.split.prodCongr (ContinuousLinearEquiv.refl ℝ W.P)).trans (ContinuousLinearEquiv.prodAssoc ℝ _ _ _))

def read : (A.box.X × A.box.Y) ≃L[ℝ] W.Inputs :=
  (A.free.trans T.H.free).prodCongr (W.stateEquiv T A)

theorem read_original (z) : W.original (W.read T A z) = T.proj.old (A.old z) := by
  rw [A.exact_old]
  rfl

theorem read_physical (z) : W.physical (W.read T A z) = A.H.push z := by
  rw [A.agree]
  refine Prod.ext ?_ ?_
  · rw [A.exact_old]; rfl
  apply W.slots.split.injective
  rw [show (W.physical _).2 = W.slots.split.symm _ from rfl,W.slots.split.apply_symm_apply]
  change _ = W.slots.split (T.H.state (A.old z))
  rw [T.proj.states,W.read_original,A.exact_old]
  rfl

theorem read_hit (he : ∀ i, W.original (p i) = B.box.atHit (σ i)) (i : ℕ) :
    W.read T A (A.box.atHit i) = p (T.σ i) := by
  have ht := W.read_physical T A (A.box.atHit i)
  rw [A.agree,A.hit,T.hit] at ht
  have hu := W.read_original T A (A.box.atHit i)
  rw [A.hit,T.previous] at hu
  have hg (q : W.Inputs) : (W.slots.split (W.physical q).2).2 = q.2.2.1 :=
    congrArg Prod.snd (W.slots.split.apply_symm_apply _)
  have hp := congrArg (fun q => (W.slots.split q.2).2) ht
  simp only [comp_apply,hg] at hp
  have h₁ := congrArg Prod.fst ht
  have h₂ := congrArg Prod.snd (hu.trans (he _).symm)
  exact Prod.ext h₁ (Prod.ext h₂ (Prod.ext hp (A.extra i)))

theorem read_goes {c} (hx : Tendsto p atTop (W.ranges c)) (he : ∀ i, W.original (p i) = B.box.atHit (σ i))
    (hd : Tendsto T.H.free T.box.free D.box.drift) :
    Tendsto (W.read T A) A.box.ranges (W.ranges c) := by
  let q := W.read T A
  have h₁ : Tendsto (Prod.fst ∘ q) A.box.ranges D.box.drift :=
    (hd.comp (tendsto_fst.comp A.goes)).congr' (Eventually.of_forall fun z => by
      change T.H.free (A.old z).1 = _; rw [A.exact_old]; rfl)
  have h₂ : Tendsto (Prod.fst ∘ q) A.box.ranges (comap W.project B.box.free) := by
    apply tendsto_comap_iff.mpr
    exact (tendsto_fst.comp (T.proj.goes.comp A.goes)).congr' (Eventually.of_forall fun z =>
      congrArg Prod.fst (W.read_original T A z).symm)
  have ht : Tendsto (W.stateEquiv T A ∘ A.box.y) atTop (𝓝 (B.box.b,c)) :=
    ((tendsto_snd.comp hx).comp T.inc.tendsto_atTop).congr'
      (Eventually.of_forall fun i => congrArg Prod.snd (W.read_hit T A he i).symm)
  have hv := (W.stateEquiv T A).continuous.tendsto A.box.b
  rw [tendsto_nhds_unique (hv.comp A.box.hy) ht] at hv
  exact (tendsto_inf.mpr ⟨h₁,h₂⟩).prodMk (hv.comp tendsto_snd)

end Hilbert16.Insertion.Workspace
