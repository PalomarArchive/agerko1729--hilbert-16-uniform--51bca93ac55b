module

public import Hilbert16.Interior.SectorSubstitute
public import Hilbert16.Interior.SectorBuffers

@[expose] public section

/-! # Substitution data for lateral kernels -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace Canvas
open Moving
variable {r i t : Fin (n+1)} (P : L.Canvas bg J) {V : Point n Y → ℂ}
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}

open Function Metric
variable {X : Type} {S : Set X} {q : ℕ} {hq : q ≤ n+1} {a : Filter (Point n Y)}
    [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] {W : Point n Y → ℂ} {g h : Y → ℂ}

open Sector
variable [CompleteSpace Y] {I : Type} [Fintype I] (D : Disc I)
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] {J' : Set Z}
    {b s δ ρ u : ℝ} (H : Row J' b s)

namespace Disc
structure Fill (a : Filter (Point n Y)) (hq : q ≤ n+1) where
  E : Point n Y → I → ℂ
  e : Y → I → ℂ
  track : ∀ i,P.Track a (fun w => E w i) hq (fun y => e y i)
  maps : MapsTo e J D.within
  mem : ∀ᶠ w in a,w.2 ∈ J ∧ E w ∈ D.within

variable {P D}
namespace Fill
variable (F : D.Fill P a hq)
def point (w : Point n Y) := attach w (F.E w)
def centre (y : Y) := (y,F.e y)

omit [CompleteSpace Y] [IsScalarTower ℝ ℂ Y] in
lemma analytic : AnalyticOnNhd ℂ F.centre J := fun _ hy =>
  analyticAt_id.prod (analyticAt_pi_iff.mpr fun i => (F.track i).analytic _ hy)

theorem apply {W : Point n (Y × (I → ℂ)) → ℂ} {g : Y × (I → ℂ) → ℂ}
    (hw : (P.over D.closed).Normal W hq g)
    (he : ∀ᶠ w in a,AnalyticOnNhd ℂ (W ∘ attach w) D.closed) :
    P.Track a (W ∘ F.point) hq (g ∘ F.centre) :=
  D.substitute F.track F.maps (Normal.track hw) ((F.mem.and he).mono fun _ hx => ⟨hx.1.1,hx.1.2,hx.2⟩)

end Fill
end Disc

namespace Pivots
variable (B' : Pivots L r)
def entry (e : Bool) (b : ℝ) (w : Point n Y) :=
  0 ≤ (B'.clock w).re ∧ 0 ≤ Interior.Contour.im (B'.tag e w) (B'.clock w) ∧ 4*max 1 b < B'.u*‖B'.clock w‖

omit [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
lemma sector {e : Bool} {w : Point n Y} (he : B'.entry e b w)
    {z : ℂ} (hz : ‖z - B'.u‖ ≤ B'.u/20) :
    z*B'.clock w ∈ (half (B'.tag e w) b).region := by
  let t := (B'.u:ℂ)*B'.clock w
  have ht : ‖t‖ = B'.u*‖B'.clock w‖ := by simp [t,abs_of_pos B'.small]
  refine Interior.Contour.sector_of_near (z:=t) ?_ ?_ ?_ (ht ▸ he.2.2)
  · simpa [t,Complex.mul_re] using mul_nonneg B'.small.le he.1
  · rw [show t = _*_ from rfl,Interior.Contour.im_mul]; exact mul_nonneg B'.small.le he.2.1
  rw [ht,show t = _*_ from rfl,← sub_mul,norm_mul]
  linarith only [mul_le_mul_of_nonneg_right hz (norm_nonneg (B'.clock w))]

omit [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] in
lemma bounded_sector (e : Bool) (ht : 4*max 1 b < B'.u) (A : Carrier J) (he : A.rate = B'.u) {y : Y} (hy : y∈J) :
    A.val y ∈ (half e b).region ∧ 1 ≤ ‖A.val y‖ := by
  rw [← he] at ht
  have hn : ‖(A.rate:ℂ)‖ = A.rate := by simp [abs_of_pos A.pos]
  refine ⟨Interior.Contour.sector_of_near (z:=(A.rate:ℂ)) A.pos.le ?_ (by rw [hn]; exact A.near _ hy)
    (by rwa [hn]),by linarith [A.lower hy,le_max_left 1 b]⟩
  cases e <;> simp [Interior.Contour.im]

end Pivots
end Canvas
end Hilbert16.Flags.Layout
