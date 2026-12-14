module

public import Hilbert16.Interior.SectorCentre

@[expose] public section

/-! # Ordinary functions and signed exponential prefactors -/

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


open Function
def sparse (i : Fin (n+1)) : Catalogue i Empty := ⟨Empty.elim,fun j => j.elim⟩
omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] in
theorem sparse_safe (i : Fin (n+1)) : P.Prepared (sparse i) := fun _ _ j => j.elim

theorem plain {I : Type} [Fintype I] {H : Catalogue i I} (h : P.Prepared H) (hs : H.Plain J (L.proper bg) W g) :
    P.Normal W i.isLt g := by
  obtain ⟨D,hd,hc⟩ := P.produces_plain h hs
  exact ⟨D,hd,fun _ => hc⟩

theorem ordinary (hg : AnalyticOnNhd ℂ g J) (h : q ≤ n+1) : P.Normal (g ∘ Prod.snd) h g := by
  cases q with
  | zero =>
    let D : Tree n Y 0 := .tip g
    have hl : D.Legal J := fun _ => hg
    have hc : P.Centered D h g := ⟨rfl,rfl,fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩
    exact ⟨D,⟨fun _ _ => rfl,hl,trivial,hc.parent hl,fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial,
      fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial,fun _ _ => trivial⟩,fun _ => hc⟩
  | succ q => exact P.plain (P.sparse_safe (top h)) (.ord hg)

def liftWeight (i : Fin (n+1)) (c : Fin (n+1) → ℝ) (x : Point n Y) :=
  Complex.exp (-(∑ j ∈ Finset.Iio i,(c j : ℂ)*x.1 j))

theorem low_exp (i : Fin (n+1)) (c : Fin (n+1) → ℝ) :
    P.Produces (liftWeight i c) i.isLt.le := by
  by_cases hi : i=0
  · subst i
    refine (P.ordinary (g:=fun _ => 1) (fun _ _ => analyticAt_const) (Nat.zero_le _)).congr ?_ |>.produces
    intro x hx
    have hz : Finset.Iio (0:Fin (n+1)) = ∅ := by ext; simp
    simp [liftWeight,hz]
  have hv : (sparse (prev i)).Reads J (L.proper bg) (liftWeight i c) := by
    refine Catalogue.Reads.single (exponent (prev i) c) (H:=fun _ => 1) (fun _ _ => analyticAt_const) ?_
    intro x _
    rw [View.word_eq,← Moving.iio_prev hi,mul_one]
    rfl
  have h := (P.produces_read (P.sparse_safe _) hv).supports (g:=fun _ => 0) (o:=False) id
  exact (h.lower hi).produces

variable {P}
theorem Supports.weight {j : ℕ} (h : P.Supports W i.isLt.le (j=0 ∧ o) g) (c : Fin (n+1) → ℝ) :
    P.Supports (liftWeight i ((j:ℝ) • c)*W) i.isLt.le (j=0 ∧ o) g := by
  by_cases he : j=0
  · subst j
    exact h.congr fun _ _ => by simp [liftWeight]
  exact ((P.low_exp _ _).mul h.produces).supports (fun hh => he hh.1)

end Canvas
end Hilbert16.Flags.Layout
