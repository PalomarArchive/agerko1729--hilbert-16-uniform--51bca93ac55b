module

public import Hilbert16.Flags.LinkedScales
public import Hilbert16.Flags.AxisComplex

@[expose] public section

/-! The center rule for a prepared pivot when the dependent backgrounds
factor through the remaining ordinary coordinates. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α : Type} {B : Box} {D : System α} {A : B.Axis} {G : StateGraph D B}
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ}

lemma standard_linked (ha : ∀ i, D.M.dep i → AnalyticAt ℂ (bg i) (incline B.Y B.b))
    (hb : ∀ᶠ w in B.nearby, ∀ i, D.M.dep i → bg i (incline B.Y w.2) = D.bg i (G.state w)) :
    G.Calculus (incline B.Y) bg Prod.snd := by
  have hi : G.IndependentBG := by
    intro i hi
    exact ⟨Complex.re ∘ bg i ∘ incline B.Y,(Complex.reCLM.analyticAt _).comp
      (((ha i hi).restrictScalars (𝕜 := ℝ)).comp ((incline B.Y).analyticAt _)),
      hb.mono fun _ hx => (congrArg Complex.re (hx i hi)).symm⟩
  exact G.standard_calculus hi.differential hb

variable {F : B.Scalar} {m : ℕ} (C : A.Contacts F m)
  {k : ComplexSpace A.E → ComplexSpace B.Y}

theorem Calculus.physical_lower (h : G.Calculus (incline B.Y) bg Prod.snd)
    (ha : ∀ i, D.M.dep i → AnalyticAt ℂ (bg i) (incline B.Y B.b))
    (hp : ∃ c, G.Prepared (incline B.Y) bg Prod.snd (Scales.jet F (m-1) A.dir) c)
    (hk : AnalyticAt ℂ k (incline A.E A.b)) (hk' : k (incline A.E A.b) = incline B.Y B.b)
    (he : ∀ᶠ w in A.rest.nearby, ∀ i, D.M.dep i →
      bg i (k (incline A.E w.2)) = bg i (incline B.Y (embed C w).2)) :
    ∃ H : StateGraph D A.rest, H.c = G.c ∧ H.push =ᶠ[A.rest.nearby] G.push ∘ embed C ∧
      H.Calculus (incline A.E) (fun i => bg i ∘ k) Prod.snd ∧
      H.Prepared (incline A.E) (fun i => bg i ∘ k) Prod.snd C.base A.t ∧
      G.Transport H (incline B.Y) bg Prod.snd (incline A.E) (fun i => bg i ∘ k) Prod.snd (embed C) := by
  obtain ⟨H,hc,hh⟩ := G.lower C
  have hu : H.push =ᶠ[A.rest.nearby] G.push ∘ embed C := eventually_bind.mpr hh
  have hw : A.Aligned G.W H.W C.base := fun i => hu.symm.fun_comp (D.W.Z i)
  have hv := A.root_contact C
  have hg : H.Calculus (incline A.E) (fun i => bg i ∘ k) Prod.snd := by
    apply standard_linked (fun i hi => (ha i hi).comp_of_eq hk hk')
    filter_upwards [hu,hv.nearby.eventually h.probe.linked,he] with w hu hl he i hi
    exact ((he i hi).trans (hl i hi)).trans (congrArg (Complex.ofReal ∘ D.bg i ∘ Prod.snd) hu.symm)
  obtain ⟨c,hp⟩ := hp
  exact ⟨H,hc,hu,hg,h.center_solve hp hv hw hk hk' (A.analytic_complexRead _)
    (fun y t => (A.complexRead_eq y t).symm) hg.probe⟩

theorem projected_background
    (h : ∀ i, D.M.dep i → ∀ y t,
      bg i (incline B.Y (A.read (y,A.t))) = bg i (incline B.Y (A.read (y,t)))) :
    ∀ᶠ w in A.rest.nearby, ∀ i, D.M.dep i →
      bg i (A.complexBase (incline A.E w.2)) = bg i (incline B.Y (embed C w).2) :=
  .of_forall fun w i hi => (congrArg (bg i) (A.complexRead_eq _ _)).trans (h i hi w.2 (C.base w))

end Hilbert16.Insertion.StateGraph

