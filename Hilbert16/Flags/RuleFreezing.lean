module

public import Hilbert16.Flags.RuleFilters
public import Hilbert16.Flags.Freezing.Since

@[expose] public section

/-! Freezing estimates on arbitrary moving paths persist after extending the anchor filter. -/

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

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {r v w : ℝ} {z : Point n Y} {F : Point n Y → ℂ} {E : RowFormula n Y}

lemma damping (hu : G.JetDamped i z r v) : L.JetDamped i z r v := by
  cases hu with
  | zero => exact .zero
  | cutoff j s hd ha hl hs hb =>
    rw [← h.dep] at hd
    rw [← h.child] at hl
    exact .cutoff j s hd ha hl hs hb

lemma frozen_at (hu : G.FrozenAt bg i F E q r w z) : L.FrozenAt bg i F E q r w z := by
  have hb : L.Balanced bg = G.Balanced bg := by unfold Balanced;rw [h.dep,h.coeff]
  exact ⟨hb.symm ▸ hu.reads,hu.smooth,hu.hol,hu.agrees,hu.growth,h.damping i hu.error⟩

lemma freezing_since (hu : G.FreezingSince q M bg J i F) : L.FreezingSince q M bg J i F := by
  obtain ⟨E,hE,ht⟩ := hu
  refine ⟨E,hE,?_⟩
  intro A hA β m _ B U p T ord K hv
  filter_upwards [ht A hA (h.moving T) (h.inputs T hv)] with e he N
  obtain ⟨r,hr,b,hb⟩ := he N
  rw [h.domain_active,h.domain_points,h.path_point] at hb
  exact ⟨r,hr,b,hb.mono fun _ hz => h.frozen_at i hz⟩

theorem freezing_tree {D : Tree n Y q} {hq : q ≤ n+1} {t : ℕ} (hu : G.FreezingSinceTree t M bg J D hq) :
    L.FreezingSinceTree t M bg J D hq := by
  induction q with
  | zero => trivial
  | succ q ih => exact ⟨h.freezing_since _ hu.1,fun s => ih (hu.2 s)⟩

end Hilbert16.Flags.Layout.SameRule
