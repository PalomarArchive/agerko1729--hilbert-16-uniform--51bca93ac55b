module

public import Hilbert16.Insertion.StableHeight
public import Hilbert16.Insertion.Thick

@[expose] public section

/-! An anchor for every nearby independent input in a total system.
The triangular rules are unchanged. -/

noncomputable section
open Function Set Filter Topology Asymptotics
open scoped Classical
namespace Hilbert16.Insertion
open Flags Elimination
variable {α β : Type} {D : System α}

namespace System
variable (D : System α)
local notation "κ" => (ℕ × D.box.X)
local notation "μ" => (SProd.sprod (atTop : Filter ℕ) (𝓝 (0:D.box.X)))

def nearbyAnchor (u : D.box.X) := if h : D.Total then (h (u,D.box.b)).choose else D.x 0

theorem nearby_hit (h : D.Total) (u : D.box.X) :
    D.nearbyAnchor u ∈ active D.f ∧ read D.f (D.nearbyAnchor u) = (u,D.box.b) := by
  rw [nearbyAnchor,dite_eq_left h]
  exact (h _).choose_spec

def expandAnchor (p : κ) := if D.Total then D.nearbyAnchor (D.box.translate p) else D.x p.1

def swell := map D.expandAnchor μ
instance : D.swell.NeBot := (tendsto_map : Tendsto D.expandAnchor μ _).neBot

theorem expand_active : ∀ᶠ x in μ,D.expandAnchor x ∈ active D.f := by
  by_cases h : D.Total
  · exact .of_forall fun x => by rw [expandAnchor,ite_eq_left h];exact (D.nearby_hit h _).1
  filter_upwards [(tendsto_map.comp tendsto_fst : Tendsto (D.x ∘ Prod.fst) μ _).eventually (late D.M.valid)] with x hx
  rw [expandAnchor,ite_eq_right h];exact hx

def expand_vicinity : D.Vicinity (read D.f ∘ D.expandAnchor) μ where
  σ := Prod.fst
  far := tendsto_fst
  c := D.box.b
  snd := by
    by_cases h : D.Total
    · refine tendsto_const_nhds.congr' (.of_forall fun x => ?_)
      simp only [comp_apply,expandAnchor,ite_eq_left h,(D.nearby_hit h _).2]
    refine (D.box.hy.comp tendsto_fst).congr' (.of_forall fun x => ?_)
    simp only [comp_apply,expandAnchor,ite_eq_right h]
    rfl
  drift := by
    by_cases h : D.Total
    · refine (tendsto_snd : Tendsto Prod.snd μ _).congr' (.of_forall fun x => ?_)
      simp only [comp_apply,expandAnchor,ite_eq_left h,(D.nearby_hit h _).2,Box.translate,add_sub_cancel_left]
    refine tendsto_const_nhds.congr' (.of_forall fun x => ?_)
    simp only [comp_apply,expandAnchor,ite_eq_right h]
    exact (sub_self _).symm

def wide : Layout D.f D.swell D.n :=
  (D.expand_vicinity.motion D.expand_active).orderedLayout (D.expand_vicinity.heights D.expand_active)

theorem wide_rule : D.M.SameRule D.wide := ⟨rfl,rfl,rfl⟩

theorem anchor_far (h : D.Total) : Tendsto D.nearbyAnchor D.box.drift D.swell := by
  rw [Box.drift,tendsto_map'_iff]
  exact (tendsto_map : Tendsto D.expandAnchor μ _).congr' (.of_forall fun x => ite_eq_left h)

theorem anchor_free (h : D.Total) {i} (hi : ¬D.wide.dep i) (u : D.box.X) :
    D.wide.scale i (D.nearbyAnchor u) = u (D.index hi) :=
  congrArg (fun z => z.1 (D.index hi)) (D.nearby_hit h u).2

end System

end Hilbert16.Insertion
