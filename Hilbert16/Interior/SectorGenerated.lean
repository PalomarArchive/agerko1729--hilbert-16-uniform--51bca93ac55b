module

public import Hilbert16.Flags.Freezing.Generated
public import Hilbert16.Interior.SectorCanvas

@[expose] public section

/-! # Generated powers on a canvas -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace Canvas
variable {r i : Fin (n+1)} (P : L.Canvas bg J)
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}
open Moving
variable [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] {q : ℕ} {hq : q ≤ n+1}
  {W Z : Point n Y → ℂ} {D E : Tree n Y q} {g : Y → ℂ}
  {o : Prop} {s : ℝ}

variable {I : Type} [Fintype I] (N : Catalogue i I)

def Prepared (N : Catalogue i I) := ∀ A, P.SafeBook A → ∀ j, Buffers A (extend i.isLt (N.step j))

variable {N} (hv' : P.Prepared N)
include hv'

lemma works_read {C : Type} [Fintype C] (s : C → Exponent (i.val+1))
    {H : C → Space Y (I) ℂ → ℂ} (ha : ∀ y ∈ J, ∀ u, AnalyticAt ℂ (H u) (y,0))
    (hw : ∀ x ∈ L.proper bg, W x = ∑ u,Catalogue.word i (s u) x * H u (N.args x)) :
    P.Works W (Tree.generated i.isLt (N.gen s) H) i.isLt := by
  refine ⟨fun _ hx => (hw _ hx).symm,Tree.generated_legal _ _ ha,
    SideTree.generated _ _ _ _ ha, SideNext.generated _ _ ha,?_,?_,
    fun M hs => FreezingOnTree.generated (P.positive (hs M le_rfl)) _ _ (fun A hA => hv' A (hs A hA)) ha⟩
  · intro A h β m _ B U p T ord K hK
    exact T.fits_generated _ _ (P.positive h) (hv' _ h) hK.band (fun _ hy => ha _ (hK.subset hy))
  intro A h β m _ B U p T ord K hK
  exact T.joint_generated _ _ (P.positive h) (hv' _ h) hK.band (fun _ hy => ha _ (hK.subset hy))

lemma produces_read (hr : N.Reads J (L.proper bg) W) : P.Produces W i.isLt := by
  obtain ⟨C,_,s,H,ha,hv⟩ := hr
  exact ⟨_,P.works_read hv' s ha hv⟩

lemma produces_plain (hr : N.Plain J (L.proper bg) W g) :
    ∃ D, P.Works W D i.isLt ∧ P.Centered D i.isLt g := by
  obtain ⟨H,ha,hc,hv⟩ := hr
  let s := fun _ : Unit => (0:Exponent (i.val+1))
  let D := Tree.generated i.isLt (N.gen s) (fun _ => H)
  have he := center_generated (L := L) (bg := bg) i.isLt (N.gen s) () (fun _ => Subsingleton.elim _ _)
    rfl (F := fun _ => H) hc (fun _ hy _ => ha _ hy)
  refine ⟨D,P.works_read hv' s (fun _ hy _ => ha _ hy) ?_,he.1,he.2.1,fun A h => he.2.2 A (P.positive h) (hv' _ h)⟩
  intro x hx
  simpa [s] using hv _ hx

end Canvas
end Hilbert16.Flags.Layout
