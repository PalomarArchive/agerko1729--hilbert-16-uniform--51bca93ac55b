module

public import Hilbert16.Transfer.Relative.Join
public import Hilbert16.Flags.Freezing.Tree

@[expose] public section

/-! # One buffer threshold for all rows and passive charts in a transfer -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical

structure Canvas (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) (J : Set Y) where
  SafeBook : ℝ → Prop
  safeBook : ∀ᶠ A in atTop, SafeBook A
  positive : ∀ {A}, SafeBook A → 0 < A

namespace Canvas
variable {r i : Fin (n+1)} (P : L.Canvas bg J)
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}
open Moving
variable [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] {q : ℕ} {hq : q ≤ n+1}
  {W Z : Point n Y → ℂ} {D E : Tree n Y q} {g : Y → ℂ}
  {o : Prop} {s : ℝ}


def Frozen (i : Fin (n+1)) (W : Point n Y → ℂ) :=
  ∀ M, (∀ A ≥ M, P.SafeBook A) → L.FreezingOn M bg J i W

structure Works (W : Point n Y → ℂ) (D : Tree n Y q) (hq : q ≤ n+1) : Prop where
  value : EqOn D.root W (L.proper bg)
  legal : D.Legal J
  side : L.SideTree bg J D hq
  parent : L.SideNext bg J D.root q
  fits : ∀ A, P.SafeBook A → L.FitsAll A bg J D hq
  joint : ∀ A, P.SafeBook A → L.JointAll A bg J D hq
  freezing : ∀ M, (∀ A ≥ M, P.SafeBook A) → L.FreezingOnTree M bg J D hq

structure Centered (D : Tree n Y q) (hq : q ≤ n+1) (g : Y → ℂ) : Prop where
  clean : D.Clean
  eq : D.centerValue = g
  limit : ∀ A, P.SafeBook A → L.ConcentratesAll A bg J D hq

def Produces (W : Point n Y → ℂ) (hq : q ≤ n+1) := ∃ D, P.Works W D hq

variable {P}
omit [IsScalarTower ℝ ℂ Y] in
lemma Works.congr (h : P.Works W D hq) (he : EqOn W Z (L.proper bg)) : P.Works Z D hq :=
  ⟨h.value.trans he,h.legal,h.side,h.parent,h.fits,h.joint,h.freezing⟩

omit [IsScalarTower ℝ ℂ Y] [m.NeBot] in
lemma Works.eval_eq (h : P.Works W D hq) (ho : T.Inputs bg J K ord) :
    T.eval ord D.root =ᶠ[T.points 0 (T.zone 0)] T.eval ord W :=
  ho.proper.mono fun _ hx => h.value hx

omit [IsScalarTower ℝ ℂ Y] in
lemma Works.mul (h : P.Works W D hq) (he : P.Works Z E hq) : P.Works (W*Z) (D.product E) hq := by
  refine ⟨?_,h.legal.product he.legal,h.side.product he.side h.legal he.legal,
    by rw [Tree.product_root]; exact h.parent.mul he.parent,?_,?_,
    fun M hh => (h.freezing M hh).product (he.freezing M hh)⟩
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
    by rw [Tree.sum_root]; exact SideNext.sum s (fun j hj => (h j hj).parent),?_,?_,
    fun M hh => FreezingOnTree.sum s (fun j hj => (h j hj).freezing M hh)⟩
  · intro x hx
    rw [Tree.sum_root,Finset.sum_apply,Finset.sum_apply]
    exact Finset.sum_congr rfl fun j hj => (h j hj).value hx
  · intro A hs β m _ B U p T ord K hK
    exact T.fits_sum s (fun j hj => (h j hj).legal) (fun j hj => (h j hj).fits _ hs T hK)
  intro A hs β m _ B U p T ord K hK
  exact T.joint_sum s (fun j hj => (h j hj).joint _ hs T hK)

variable (P)

def Supports (W : Point n Y → ℂ) (hq : q ≤ n+1) (o : Prop) (g : Y → ℂ) :=
  ∃ D, P.Works W D hq ∧ (o → P.Centered D hq g)

def Valid (i : Fin (n+1)) (W : Point n Y → ℂ) :=
  ∀ {β : Type} {m : Filter β} [m.NeBot] {A B U p : ℝ} (T : L.Moving m A B U p)
    {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord → P.SafeBook A →
    T.RowRegular i (T.eval ord W) ∧ T.JointRow ord i W ∧ T.PoleSmall i (fun x => ‖T.eval ord W x‖)

def Converges (i : Fin (n+1)) (W : Point n Y → ℂ) (g : Y → ℂ) :=
  ∀ {β : Type} {m : Filter β} [m.NeBot] {A B U p : ℝ} (T : L.Moving m A B U p)
    {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord → P.SafeBook A →
    ∀ {l' : Filter (β × ℂ)}, l' ≤ T.points 0 (T.annulus i) →
      ∀ {y : Y}, y ∈ K → Tendsto ord l' (𝓝 y) → Tendsto (T.eval ord W) l' (𝓝 (g y))

variable {P}
omit [IsScalarTower ℝ ℂ Y] in
lemma Valid.parent (hv : P.Valid i W) : L.SideNext bg J W (i.val+1) := by
  refine side_next_small ?_
  filter_upwards [P.safeBook] with A hs β m _ B U p T ord K h
  exact (hv T h hs).2.2

omit [IsScalarTower ℝ ℂ Y] in
lemma Supports.produces (h : P.Supports W hq o g) : P.Produces W hq :=
  ⟨_,h.choose_spec.1⟩

omit [IsScalarTower ℝ ℂ Y] in
lemma Produces.supports (h : P.Produces W hq) (ho : ¬o) : P.Supports W hq o g :=
  ⟨_,h.choose_spec,fun hp => (ho hp).elim⟩

omit [IsScalarTower ℝ ℂ Y] in
lemma Produces.mul (h : P.Produces W hq) (hh : P.Produces Z hq) : P.Produces (W*Z) hq :=
  ⟨_,h.choose_spec.mul hh.choose_spec⟩

omit [IsScalarTower ℝ ℂ Y] in
lemma Supports.congr (h : P.Supports W hq o g) (he : EqOn W Z (L.proper bg)) : P.Supports Z hq o g :=
  ⟨_,h.choose_spec.1.congr he,h.choose_spec.2⟩

omit [IsScalarTower ℝ ℂ Y] in
lemma Supports.imp {o' : Prop} (h : P.Supports W hq o g) (ho : o' → o) : P.Supports W hq o' g :=
  ⟨_,h.choose_spec.1,fun he => h.choose_spec.2 (ho he)⟩

omit [IsScalarTower ℝ ℂ Y] in
lemma Supports.lower (hi : i ≠ 0) (h : P.Supports W (prev i).isLt o g) : P.Supports W i.isLt.le o g := by
  have hp : (prev i).val+1 = i.val := by
    have hv : i.val ≠ 0 := fun hv => hi (Fin.ext hv)
    unfold prev; simp only; omega
  have h' : P.Supports W (q := (prev i).val+1) (prev i).isLt o g := h
  simpa only [hp] using h'

omit [IsScalarTower ℝ ℂ Y] in
omit [NormedSpace ℝ Y] in
lemma Centered.step {D : Tree n Y (i.val+1)} (h : P.Centered (D.next 0) i.isLt.le g)
    (hc : D.Clean) (hv : P.Converges i D.root g) : P.Centered D i.isLt g := by
  refine ⟨hc,h.eq,?_⟩
  intro A hs β m _ B U p T ord K ho
  refine ⟨?_,h.limit _ hs T ho⟩
  intro k hk y hy he
  rw [Tree.centerValue,h.eq]
  exact hv T ho hs hk hy he

end Canvas
end Hilbert16.Flags.Layout
