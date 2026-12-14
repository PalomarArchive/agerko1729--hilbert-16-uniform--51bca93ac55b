module

public import Hilbert16.Interior.SectorCircle

@[expose] public section

/-! # Arithmetic for logarithmic integral coefficients -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace Canvas
variable {r i t : Fin (n+1)} (P : L.Canvas bg J) {V : Point n Y → ℂ}
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}

open Function Metric
variable {X : Type} {S : Set X} {q : ℕ} {hq : q ≤ n+1} {a : Filter (Point n Y)}
    [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] {W : Point n Y → ℂ} {g h : Y → ℂ}

open Sector.LogCircle
variable {P}
lemma near_slit {v z : ℂ} (hz : z∈rim) (hv : ‖v-z‖ ≤ 1/4) : v/z ∈ Complex.slitPlane := by
  apply Or.inl
  apply right
  rw [show v/z-1 = (v-z)/z by rw [sub_div,div_self (rim_ne hz)],norm_div,rim_norm hz]
  linarith

lemma near_nonzero {v z : ℂ} (hz : z∈rim) (hv : ‖v-z‖ ≤ 1/4) : v ≠ 0 := by
  rintro rfl
  rw [zero_sub,norm_neg,rim_norm hz] at hv
  norm_num at hv

variable {Z : Point n Y → ℂ} {u : Y → ℂ} (hz : P.Track a Z hq u)
    (hl : ∀ y∈J,u y∈rim) (hv : P.Track a V hq g)
include hz hl hv
omit [IsScalarTower ℝ ℂ Y] in
lemma Track.trace (hg : ∀ y∈J,‖g y-u y‖ ≤ 1/4) :
    P.Track a (fun w => Complex.log (V w/Z w)) hq (fun y => Complex.log (g y/u y)) :=
  (hv.div hz (fun _ h => rim_ne (hl _ h))).clog fun _ h => near_slit (hl _ h) (hg _ h)

variable {W' : Point n Y → ℂ → ℂ} {g' : Y → ℂ → ℂ}
omit hv
theorem Track.log_term (hv : P.Track a (fun w => W' w (Z w)) hq (fun y => g' y (u y)))
    (hw : P.Track a W hq h) (hg : ∀ y∈J,‖g' y (u y)-u y‖ ≤ 1/4) (j : ℕ) :
    P.Track a (fun w => term (W' w) (W w) j (Z w)) hq (fun y => term (g' y) (h y) j (u y)) := by
  by_cases he : j=0
  · simp only [term,he,↓reduceIte,Sector.LogCircle.trace,sub_zero]
    exact Track.trace hz hl hv hg
  simp only [term,he,↓reduceIte]
  have hi := (hw.neg.div hv (fun _ h => near_nonzero (hl _ h) (hg _ h))).pow j
  exact ((Track.const ((-1:ℂ)^(j+1))).mul hi).div (Track.const j) (fun _ _ => Nat.cast_ne_zero.mpr he)

omit hz hl
lemma Track.prod {I : Type} {s : Finset I} {v : I → Point n Y → ℂ} {u : I → Y → ℂ}
    (h : ∀ j∈s,P.Track a (v j) hq (u j)) :
    P.Track a (fun w => ∏ j∈s,v j w) hq (fun y => ∏ j∈s,u j y) := by
  induction s using Finset.induction with
  | empty => simpa only [Finset.prod_empty] using (Track.const (P:=P) (a:=a) (hq:=hq) 1)
  | @insert j s hj ih =>
    simp only [Finset.prod_insert hj]
    exact (h _ (Finset.mem_insert_self _ _)).mul (ih fun _ ht => h _ (Finset.mem_insert_of_mem ht))

theorem Track.log_series {V : Point n Y → ℕ → ℂ} {g : Y → ℕ → ℂ}
    (h : ∀ j,P.Track a (fun w => V w j) hq (fun y => g y j)) (j : ℕ) :
    P.Track a (fun w => Sector.LogCircle.Series.coeff (V w) j) hq (fun y => Sector.LogCircle.Series.coeff (g y) j) := by
  unfold Sector.LogCircle.Series.coeff
  refine Track.sum (s:=Sector.LogCircle.Series.cut j) (fun b _ => ?_)
  exact (Track.const ((-1:ℂ)^(b.1+1)/b.1)).mul (Track.prod (s:=Finset.univ) fun i _ => h (b.2 i))

end Canvas
end Hilbert16.Flags.Layout
