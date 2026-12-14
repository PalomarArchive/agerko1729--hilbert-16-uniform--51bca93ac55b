module

public import Hilbert16.Flags.RuleDomains
public import Hilbert16.Flags.InteriorFilter

@[expose] public section

/-! The interior and side filters test arbitrary moving families and hence depend only on the path rule. -/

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

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y]

lemma inputs (ht : T.Inputs bg J K ord) : (S).Inputs bg J K ord := by
  obtain ⟨hu,⟨hk,hv,ha⟩,hb,M,hM⟩ := ht
  refine ⟨hu,⟨hk,?_,?_⟩,?_,M,?_⟩
  · rw [h.domain_zone,h.domain_points];exact hv
  · rw [h.domain_zone,h.domain_points];exact ha
  · rw [h.domain_zone,h.domain_points,← h.dep];exact hb
  filter_upwards [hM] with x hx
  obtain ⟨ha,hs,hb,hr⟩ := hx
  rw [h.dep] at ha hs hb hr
  exact ⟨ha,hs,hb,hr⟩

theorem side_le : L.sideFilter bg J i ≤ G.sideFilter bg J i := by
  rintro s ⟨q,ha⟩
  refine ⟨q,?_⟩
  filter_upwards [ha] with A ha β m _ B U p T ord K ht
  have hh := ha (h.moving T) (h.inputs T ht)
  rwa [h.domain_flank,h.path_point] at hh

theorem interior_le {y : Y} : L.interiorFilter bg y ≤ G.interiorFilter bg y := by
  rintro s ⟨J,hJ,q,ha⟩
  refine ⟨J,hJ,q,?_⟩
  filter_upwards [ha] with A ha β m _ B U p T ord K ht
  have hh := ha (h.moving T) (h.inputs T ht)
  rwa [h.domain_core,h.domain_points,h.path_point] at hh

theorem side_tree {D : Tree n Y q} {hq : q ≤ n+1} (ht : G.SideTree bg J D hq) :
    L.SideTree bg J D hq := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨fun W hw hc => ?_,fun s => ih (ht.2 s)⟩
    obtain ⟨hu,hv⟩ := ht.1 W hw hc
    have he : L.sideFilter bg W (top hq) = G.sideFilter bg W (top hq) :=
      le_antisymm (h.side_le _) (h.symm.side_le _)
    rw [← he] at hu hv
    exact ⟨hu,hv⟩

end Hilbert16.Flags.Layout.SameRule
