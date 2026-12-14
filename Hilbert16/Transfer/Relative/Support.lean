module

public import Hilbert16.Transfer.Relative.Unary

@[expose] public section

/-! Statements about individual rows are uniform in the
test. Center information follows only the zero branch. -/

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

variable {o : Prop} {s : ℝ}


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

def TaylorStep (i : Fin (n+1)) (W Z : Point n Y → ℂ) (H : ℕ → Point n Y → ℂ) :=
  ∀ {β : Type} {m : Filter β} [m.NeBot] {A B U p : ℝ} (T : L.Moving m A B U p)
    {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord → P.SafeBook A →
    ∀ {edge : Filter (β × ℂ)}, T.Border i edge → ∀ a > (0:ℝ), Expansion.Estimate edge (T.re i) (T.eval ord Z) a →
      ∀ d : ℝ, ∀ N : ℕ, d+1 ≤ N*(a/2) → Expansion.Estimate edge (T.re i)
        (T.eval ord W-∑ k ∈ Finset.range N,T.eval ord (H k)*(T.eval ord Z)^k) d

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

end SmallSlope
end Hilbert16.Flags.Layout
