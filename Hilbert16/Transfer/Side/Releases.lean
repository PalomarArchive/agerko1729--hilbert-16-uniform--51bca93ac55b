module

public import Hilbert16.Transfer.Comparable.Certified
public import Hilbert16.Transfer.Side.Index

@[expose] public section

/-! Child rows of comparable actions remain subexponential
and preserve their transitions on all moving sides. -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace Comparable
variable {r i : Fin (n+1)} {V : L.View bg J r} {I : Type*} {M : Cluster.Letters I} 
  {F : Cluster.Family M J} (P : Comparable V F)
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}

variable [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] [l.NeBot] {q : ℕ}


def ReleasesSide (v : P.R.Keys) (q : ℕ) (hq : q ≤ n+1) := ∃ D : Tree n Y q,
  (∀ x ∈ P.valid, P.row v x = D.root x) ∧ P.Works D hq ∧
  L.SideTree bg J D hq ∧ (∀ K ⊆ J, IsCompact K → Expansion.Subexponential (L.sideFilter bg K r) (height r) D.root) ∧ (v = P.R.origin → P.Centered D hq)

theorem releases_side (v : P.R.Keys) : P.ReleasesSide v r.val r.isLt.le := by
  have ht : (prev r).val+1 = r.val := by
    have h : r.val ≠ 0 := fun he => V.nonzero (Fin.ext he)
    unfold prev; simp only; omega
  suffices P.ReleasesSide v ((prev r).val+1) (prev r).isLt by simpa only [ht] using this
  have sv {C : Type} [Fintype C] (s : C → Exponent ((prev r).val+1))
      {H : C → Space Y V.Slots ℂ → ℂ} (ha : ∀ y ∈ J, ∀ u, AnalyticAt ℂ (H u) (y,0)) :
      ∀ K ⊆ J, IsCompact K → Expansion.Subexponential (L.sideFilter bg K r) (height r)
        (Tree.generated (prev r).isLt (V.book.gen s) H).root := by
    intro K hK hc
    have he : (prev r).val+1+1 ≤ n+1 := by rw [ht]; exact r.isLt
    have hh := side_child_generated (L := L) (bg := bg) he (V.book.gen s) (fun _ hy => ha _ (hK hy)) hc
    rwa [show top he = r from Fin.ext ht] at hh
  by_cases he : v = P.R.origin
  · subst v
    obtain ⟨H,ha,hc,hv⟩ := P.origin_plain
    let s := fun _ : Unit => (0:Exponent ((prev r).val+1))
    let h := (prev r).isLt
    let D := Tree.generated h (V.book.gen s) (fun _ => H)
    have he := center_generated (L := L) (bg := bg) h (V.book.gen s) () (fun _ => Subsingleton.elim _ _)
      rfl (F := fun _ => H) hc (fun _ hy _ => ha _ hy)
    refine ⟨D,?_,P.works_read s (fun _ hy _ => ha _ hy),
      SideTree.generated L bg h _ (fun _ hy _ => ha _ hy),sv s (fun _ hy _ => ha _ hy),fun _ =>
      ⟨he.1,he.2.1,fun A h => he.2.2 A h.1 h.2.2.2⟩⟩
    intro x hx
    change P.row _ x = ∑ _u : Unit, Catalogue.word (prev r) 0 x * H (V.book.args x)
    simpa using hv _ hx
  obtain ⟨C,_,s,H,ha,hv⟩ := P.row_read v
  exact ⟨Tree.generated (prev r).isLt (V.book.gen s) H,hv,P.works_read s ha,
    SideTree.generated L bg _ _ ha,sv s ha,fun h => (he h).elim⟩

end Comparable
end Hilbert16.Flags.Layout


