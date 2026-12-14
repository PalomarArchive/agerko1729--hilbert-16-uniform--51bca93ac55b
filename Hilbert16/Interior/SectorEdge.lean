module

public import Hilbert16.Interior.SectorTransfer
public import Hilbert16.Interior.SectorReading

@[expose] public section

/-! # Passing from the primary collar to exponential error estimates -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace Canvas
open Moving Sector
variable {r i t : Fin (n+1)} (P : L.Canvas bg J) {V : L.View bg J r} {D : Pivots L r} {s : ℝ}
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}

namespace Gauge
open Interior Function Metric
variable {P} (G : Gauge D V) {a : Filter (Point n Y)} {b C : ℝ}

abbrev speed (r : Fin (n+1)) (w : Point n Y) := (w.1 r).re

structure Edge (a : Filter (Point n Y)) : Prop where
  ambient : a ≤ G.air
  fast : Tendsto (speed r) a atTop
  width : ∀ A : ℝ,∀ᶠ w in a,A*speed r w ≤ κ D w
  growth : ∀ ε > (0:ℝ),∀ᶠ w in a,Real.log (2+‖G.Q w‖) ≤ ε*speed r w
  reach : ∀ᶠ w in a,D.v/2*speed r w ≤ (G.len w).re

theorem edge {l' : Filter (β × ℂ)} (hh : T.Border r l') (h : T.Inputs bg J K ord) (hA : G.Buffered A) :
    G.Edge (Filter.map (T.point ord) l') := by
  have ht := G.motion h hA
  refine ⟨ht.mono_left hh.zone,tendsto_map'_iff.mpr ((T.re_large r 0).mono_left hh.zone),?_,?_,
    (G.primary.high_lower h hA.1 hA.2.1).filter_mono hh.zone⟩
  · intro A
    have hu : 0 < |A|+1 := by positivity
    rw [eventually_map]
    filter_upwards [hh.narrow (div_pos D.large hu),((T.re_large r 0).eventually_ge_atTop 0).filter_mono hh.zone] with x hx hn
    rw [T.modulus_eq,div_mul_eq_mul_div,le_div_iff₀ hu] at hx
    change A*T.re r x ≤ D.v*‖T.Z r x‖
    linarith [mul_le_mul_of_nonneg_right (le_abs_self A) hn]
  intro ε he
  have hp : ∀ᶠ x in T.points 0 (T.zone r), ‖G.Q (T.point ord x)‖ ≤ (2*D.v)*T.modulus r x := by
    filter_upwards [ht.eventually G.flight.bounds] with x hx
    rw [T.modulus_eq,mul_assoc]; exact hx.2
  exact ((T.major_growth le_rfl hp).log_bound (T.re_large r 0) he).filter_mono hh.zone

def charge (s : ℝ) (i : Fin (n+1)) := if i=r then s*D.v else if i<r then s*G.primary.c i else 0
def damp (s : ℝ) (w : Point n Y) := Complex.exp (-(s:ℂ)*G.len w)
def coefficient (s : ℝ) (j : ℕ) (y : Y) := Complex.exp (-(s:ℂ)*G.primary.a y)^j

lemma head (hs : 0 < s) : Head (G.charge s) r :=
  ⟨by simp [charge,hs,D.large],fun i hi => by simp [charge,hi.ne',hi.not_gt]⟩

lemma separate (s : ℝ) (j : ℕ) (w : Point n Y) :
    G.damp s w ^ j = weighted (G.charge s) w^j * G.coefficient s j w.2 := by
  have he : linear (G.charge s) w = (s:ℂ)*((D.v:ℂ)*w.1 r+∑ i∈Finset.Iio r,(G.primary.c i:ℂ)*w.1 i) := by
    rw [linear,← Finset.sum_subset (Finset.subset_univ (insert r (Finset.Iio r))) (by
      intro i _ hi
      simp only [Finset.mem_insert,Finset.mem_Iio,not_or] at hi
      simp [charge,hi.1,hi.2]),Finset.sum_insert (by simp)]
    rw [mul_add,Finset.mul_sum]
    congr 1
    · simp [charge,mul_assoc]
    exact Finset.sum_congr rfl fun _ hi => by
      have ht := Finset.mem_Iio.mp hi
      simp [charge,ht,ht.ne,mul_assoc]
  rw [coefficient,← mul_pow]
  change Complex.exp (-(s:ℂ)*G.len w)^j = (Complex.exp (-linear (G.charge s) w)*_)^j
  rw [he,← Complex.exp_add,len,View.Clock.high,View.Clock.low]
  congr 2
  ring

end Gauge
end Canvas
end Hilbert16.Flags.Layout
