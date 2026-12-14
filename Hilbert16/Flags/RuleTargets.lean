module

public import Hilbert16.Flags.RuleCosts
public import Hilbert16.Flags.RuleFreezing
public import Hilbert16.Flags.Differentiate.Iterate

@[expose] public section

/-! A signed model supplies the initial independent tests for every layout with the same analytic paths. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.SameRule
open Transfer
variable {α β Y : Type} {l k : Filter α} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} {G : Layout f k n} (h : L.SameRule G)
  {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p M : ℝ} {m : Filter β}
  (P : L.TestPath a b A B U p) (T : L.Moving m A B U p) (i : Fin (n+1)) (δ : ℝ)
  {ord : β × ℂ → Y} {J K : Set Y} {bg : Fin (n+1) → Y → ℂ}
local notation "S" => h.moving T
include h

theorem near_tree [NormedAddCommGroup Y] [NormedSpace ℂ Y] {D : Tree n Y q} {hq : q ≤ n+1}
    (ht : G.NearTree bg J D hq) : L.NearTree bg J D hq := by
  obtain ⟨hu,t,ht⟩ := ht
  refine ⟨hu,t,?_⟩
  filter_upwards [ht] with A ha β m _ B U p T ord K hv
  have hh := ha (h.moving T) (h.inputs T hv)
  rw [h.moving_delay] at hh
  exact h.near_fits (T.delay t) hh

variable {ι : Type} [Fintype ι] {y : ι → ℝ} {E : Tree n (ι→ℂ) (n+1)} {u : ℕ}
  {F : Fin (n+1) → (ι→ℂ) → ℂ} {O : Set (ι→ℂ)}

theorem target_tree [l.NeBot] (hc : L.FreezeContext M y F) (ho : O ∈ 𝓝 (Complexify.lift y))
    (ht : G.Development F O E) (hv : G.FreezingSinceTree u A F O E le_rfl) (ha : A ≤ M) :
    L.TargetTree M y F O E le_rfl :=
  (h.near_tree ht.tree).targetTree hc ho (h.side_tree ht.side) (h.freezing_tree hv) ha

end Hilbert16.Flags.Layout.SameRule
