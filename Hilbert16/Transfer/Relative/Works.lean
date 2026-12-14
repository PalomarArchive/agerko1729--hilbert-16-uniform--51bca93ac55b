module

public import Hilbert16.Flags.Freezing.Generated
public import Hilbert16.Transfer.Side.Growth
public import Hilbert16.Transfer.Relative.Book
public import Hilbert16.Flags.ModelFamily

@[expose] public section

/-! Certification on all tests with the same finite slope
catalogue. The witnesses for coefficients and expansions
are independent of the test and cutoff. -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace SmallSlope
variable {r i : Fin (n+1)} {V : L.View bg J r} {I : Type*} {M : Cluster.Letters I}
  {F : Cluster.Family M J} (P : SmallSlope V F)
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}
open Cluster (PhaseLimit)
open Cluster.Residue (Grid)
variable {t : Fin (n+1)}


open Moving
variable [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] {q : ℕ} {hq : q ≤ n+1}
  {W Z : Point n Y → ℂ} {D E : Tree n Y q} {g : Y → ℂ}


def FreeRow (i : Fin (n+1)) (W : Point n Y → ℂ) :=
  ∀ M,(∀ A ≥ M,P.SafeBook A) → L.FreezingOn M bg J i W

structure Works (W : Point n Y → ℂ) (D : Tree n Y q) (hq : q ≤ n+1) : Prop where
  value : EqOn D.root W (L.proper bg)
  legal : D.Legal J
  side : L.SideTree bg J D hq
  parent : L.SideNext bg J D.root q
  freezing : ∀ M,(∀ A ≥ M,P.SafeBook A) → L.FreezingOnTree M bg J D hq
  fits : ∀ A, P.SafeBook A → L.FitsAll A bg J D hq
  joint : ∀ A, P.SafeBook A → L.JointAll A bg J D hq

structure Centered (D : Tree n Y q) (hq : q ≤ n+1) (g : Y → ℂ) : Prop where
  clean : D.Clean
  eq : D.centerValue = g
  limit : ∀ A, P.SafeBook A → L.ConcentratesAll A bg J D hq

def Produces (W : Point n Y → ℂ) (hq : q ≤ n+1) := ∃ D, P.Works W D hq

lemma works_read {C : Type} [Fintype C] (s : C → Exponent (i.val+1))
    {H : C → Space Y (Slot P.vectors i) ℂ → ℂ} (ha : ∀ y ∈ J, ∀ u, AnalyticAt ℂ (H u) (y,0))
    (hw : ∀ x ∈ L.proper bg, W x = ∑ u,Catalogue.word i (s u) x * H u ((P.book i).args x)) :
    P.Works W (Tree.generated i.isLt ((P.book i).gen s) H) i.isLt := by
  refine ⟨fun _ hx => (hw _ hx).symm,Tree.generated_legal _ _ ha,
    SideTree.generated _ _ _ _ ha, SideNext.generated _ _ ha,?_,?_,?_⟩
  · intro M hM
    exact FreezingOnTree.generated (hM M le_rfl).1.1.1 _ _ (fun A hA => P.book_safe (hM A hA) i) ha
  · intro A h β m _ B U p T ord K hK
    exact T.fits_generated _ _ h.1.1.1 (P.book_safe h i) hK.band (fun _ hy => ha _ (hK.subset hy))
  intro A h β m _ B U p T ord K hK
  exact T.joint_generated _ _ h.1.1.1 (P.book_safe h i) hK.band (fun _ hy => ha _ (hK.subset hy))

lemma produces_read (hr : (P.book i).Reads J (L.proper bg) W) : P.Produces W i.isLt := by
  obtain ⟨C,_,s,H,ha,hv⟩ := hr
  exact ⟨_,P.works_read s ha hv⟩

lemma produces_plain (hr : (P.book i).Plain J (L.proper bg) W g) :
    ∃ D, P.Works W D i.isLt ∧ P.Centered D i.isLt g := by
  obtain ⟨H,ha,hc,hv⟩ := hr
  let s := fun _ : Unit => (0:Exponent (i.val+1))
  let D := Tree.generated i.isLt ((P.book i).gen s) (fun _ => H)
  have he := center_generated (L := L) (bg := bg) i.isLt ((P.book i).gen s) () (fun _ => Subsingleton.elim _ _)
    rfl (F := fun _ => H) hc (fun _ hy _ => ha _ hy)
  refine ⟨D,P.works_read s (fun _ hy _ => ha _ hy) ?_,he.1,he.2.1,fun A h => he.2.2 A h.1.1.1 (P.book_safe h i)⟩
  intro x hx
  simpa [s] using hv _ hx

variable {P}
omit [IsScalarTower ℝ ℂ Y] in
lemma Works.congr (h : P.Works W D hq) (he : EqOn W Z (L.proper bg)) : P.Works Z D hq :=
  ⟨h.value.trans he,h.legal,h.side,h.parent,h.freezing,h.fits,h.joint⟩

omit [IsScalarTower ℝ ℂ Y] [m.NeBot] in
lemma Works.eval_eq (h : P.Works W D hq) (ho : T.Inputs bg J K ord) :
    T.eval ord D.root =ᶠ[T.points 0 (T.zone 0)] T.eval ord W :=
  ho.proper.mono fun _ hx => h.value hx

omit [IsScalarTower ℝ ℂ Y] in
lemma Works.mul (h : P.Works W D hq) (he : P.Works Z E hq) : P.Works (W*Z) (D.product E) hq := by
  refine ⟨?_,h.legal.product he.legal,h.side.product he.side h.legal he.legal,
    by rw [Tree.product_root]; exact h.parent.mul he.parent,fun M hs => (h.freezing M hs).product (he.freezing M hs),?_,?_⟩
  · intro x hx
    rw [Tree.product_root,Pi.mul_apply,h.value hx,he.value hx]; rfl
  · intro A hs β m _ B U p T ord K hK
    exact T.fits_product hK.subset hK.band h.legal he.legal (h.fits _ hs T hK) (he.fits _ hs T hK)
  intro A hs β m _ B U p T ord K hK
  exact T.joint_product (h.joint _ hs T hK) (he.joint _ hs T hK)

omit [IsScalarTower ℝ ℂ Y] in
lemma Works.sum {κ : Type} (s : Finset κ) {v : κ → Point n Y → ℂ} {G : κ → Tree n Y q}
    (h : ∀ j ∈ s, P.Works (v j) (G j) hq) : P.Works (∑ j ∈ s,v j) (Tree.sum s G) hq := by
  refine ⟨?_,Tree.legal_sum s (fun j hj => (h j hj).legal),
    SideTree.sum s (fun j hj => (h j hj).legal) (fun j hj => (h j hj).side),
    by rw [Tree.sum_root]; exact SideNext.sum s (fun j hj => (h j hj).parent),
    fun M hs => FreezingOnTree.sum s (fun j hj => (h j hj).freezing M hs),?_,?_⟩
  · intro x hx
    rw [Tree.sum_root,Finset.sum_apply,Finset.sum_apply]
    exact Finset.sum_congr rfl fun j hj => (h j hj).value hx
  · intro A hs β m _ B U p T ord K hK
    exact T.fits_sum s (fun j hj => (h j hj).legal) (fun j hj => (h j hj).fits _ hs T hK)
  intro A hs β m _ B U p T ord K hK
  exact T.joint_sum s (fun j hj => (h j hj).joint _ hs T hK)

end SmallSlope

lemma side_proper {α' : Type*} {f' : Frame α'} {l' : Filter α'} (L : Layout f' l' n) (bg : Fin (n+1) → Y → ℂ) (J : Set Y) (i : Fin (n+1)) :
    ∀ᶠ w in L.sideFilter bg J i, w ∈ L.proper bg := by
  refine ⟨0,?_⟩
  filter_upwards [] with A β m _ B U p T ord K h
  exact h.proper.filter_mono ((T.flank_le i 0).trans (T.zone_le (Fin.zero_le i) 0))

end Hilbert16.Flags.Layout
