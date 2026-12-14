module

public import Hilbert16.Insertion.Reanchor
public import Hilbert16.Insertion.Tree

@[expose] public section

/-!
# Saturated charts restricted to ordinary graphs

The ordinary coordinates may be implicit functions of the
free inputs. Only local boundedness is used to pull the
ordered scales through the graph.
-/

noncomputable section
open Function Set Filter Topology Asymptotics
open scoped Classical
namespace Hilbert16.Insertion
open Flags Elimination
variable {α : Type} {D : System α} {B : Box}

structure StateGraph (D : System α) (B : Box) where
  free : B.X ≃L[ℝ] X D.f
  state : B.X × B.Y → Y D.f
  c : Y D.f
  total : D.Total
  inputs : Tendsto free B.free D.box.free
  target : Tendsto state B.ranges (𝓝 c)
  analytic : ∀ᶠ q in B.ranges, AnalyticAt ℝ state q
  bounded : ∀ y, ∃ K : Set (Y D.f), IsCompact K ∧ ∀ᶠ q in B.free ×ˢ 𝓝 y, state q ∈ K

  /-- Analytic fields inherited along the previous graph restriction. -/
  seeds : Set B.Scalar := ∅

namespace StateGraph
variable (G : StateGraph D B)

def push (p : B.X × B.Y) := (G.free p.1,G.state p)

theorem smooth : ∀ᶠ p in B.ranges, AnalyticAt ℝ G.push p :=
  G.analytic.mono fun _ hp => ((G.free.analyticAt _).comp analyticAt_fst).prod hp

theorem goes : Tendsto G.push B.ranges (D.box.free ×ˢ 𝓝 G.c) :=
  (G.inputs.comp tendsto_fst).prodMk G.target

theorem keep (y : B.Y) {s : Set (Space D.f)} (h : ∀ v, s ∈ D.box.free ×ˢ 𝓝 v) :
    G.push ⁻¹' s ∈ B.free ×ˢ 𝓝 y := by
  obtain ⟨K,hK,hb⟩ := G.bounded y
  have hs : Tendsto G.state (B.free ×ˢ 𝓝 y) (𝓝ˢ K) :=
    (tendsto_principal.mpr hb).mono_right principal_le_nhdsSet
  exact ((G.inputs.comp tendsto_fst).prodMk hs) (hK.mem_prod_nhdsSet_of_forall (fun v _ => h v))

def W : Scales B (D.n+1) where
  seeds := G.seeds
  Z i := D.W.Z i ∘ G.push
  grows y i := by
    intro s hs
    exact G.keep y (fun v => D.W.grows v i hs)
  separated y i j h := IsLittleO.of_bound fun _ hr => G.keep y (fun v => (D.W.separated v i j h).bound hr)

abbrev chart : Chart := ⟨B,_,G.W⟩

theorem mono (a : Exponent (D.n+1)) : G.W.monomial a = D.W.monomial a ∘ G.push := by
  funext p
  simp only [Scales.monomial,Scales.charge,Finset.sum_apply,Pi.smul_apply,comp_apply,W]

theorem reanchor : Nonempty (Reanchor D (G.push ∘ B.atHit)) :=
  D.reanchor G.total (G.goes.comp B.hits)

def initial (D : System α) (h : D.Total) : StateGraph D D.box where
  free := ContinuousLinearEquiv.refl ℝ _
  state := Prod.snd
  c := D.box.b
  total := h
  inputs := tendsto_id
  target := tendsto_snd
  analytic := Eventually.of_forall fun _ => analyticAt_snd
  bounded y := ⟨Metric.closedBall y 1,isCompact_closedBall _ _,tendsto_snd (Metric.closedBall_mem_nhds y one_pos)⟩

end StateGraph
end Hilbert16.Insertion
