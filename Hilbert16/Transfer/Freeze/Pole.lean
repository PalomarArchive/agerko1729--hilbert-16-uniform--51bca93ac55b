module

public import Hilbert16.Transfer.Freeze.Hol
public import Hilbert16.Flags.Freezing.Price
public import Hilbert16.Transfer.Annular.Small

@[expose] public section

/-! Cauchy bounds on smaller balls around a meromorphic row. The
radius can lose a fixed power of the height off the next core. -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Transfer.AnalyticSeries
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  {f : E → ℂ} {x y : E} {r M : ℝ}

lemma Bound.change (h : Bound f x r M) (hr : 0 < r) (hy : dist y x ≤ r/2) :
    ‖f y - f x‖ ≤ (M/(r/2))*dist y x := by
  let s := closedBall x (r/2)
  have hh (u : E) (hu : u ∈ s) : Bound f u (r/2) M := by
    have ht : closedBall u (r/2) ⊆ closedBall x r := by
      intro z hz
      change dist u x ≤ r/2 at hu
      change dist z u ≤ r/2 at hz
      exact (dist_triangle z u x).trans (by linarith)
    exact ⟨fun z hz => h.hol _ (ht hz),fun z hz => h.norm _ (ht hz)⟩
  have hd (u : E) (hu : u ∈ s) : DifferentiableAt ℂ f u := ((hh u hu).hol u (mem_closedBall_self (half_pos hr).le)).differentiableAt
  rw [dist_eq_norm]
  exact (convex_closedBall x (r/2)).norm_image_sub_le_of_norm_fderiv_le hd
    (fun u hu => (hh u hu).first (half_pos hr)) (mem_closedBall_self (half_pos hr).le) hy

lemma Bound.exp_change {X D : ℝ} (h : Bound f x r 1) (hX : 1 ≤ X) (hD : 0 ≤ D)
    (hr : Real.exp (-X) ≤ r) (hy : dist y x ≤ Real.exp (-((D+3)*X))) :
    ‖f y-f x‖ ≤ Real.exp (-(D*X)) := by
  have hp := (Real.exp_pos _).trans_le hr
  have ht : 2*dist y x ≤ Real.exp (-X)*Real.exp (-(D*X)) := by
    refine (mul_le_mul (show 2 ≤ Real.exp X by linarith [Real.add_one_le_exp X]) hy dist_nonneg (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]; linarith
  have ha := ht.trans (mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le)
  have hb : Real.exp (-(D*X)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hD (zero_le_one.trans hX)))
  have hc : dist y x ≤ r/2 := by linarith [mul_le_mul_of_nonneg_left hb hp.le]
  refine (h.change hp hc).trans ?_
  rw [one_div_mul_eq_div,div_le_iff₀ (half_pos hp)]
  linarith

end Hilbert16.Transfer.AnalyticSeries

namespace Hilbert16.Flags.Layout.Moving
open Transfer AnalyticSeries
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p)
  {ord : β × ℂ → Y} {i : Fin (n+1)} {e C D : ℝ} {bg : Fin (n+1) → Y → ℂ}
  {F G : Point n Y → ℂ}

def pressure (i : Fin (n+1)) (x : β × ℂ) := 1+T.re i x+costHeight i x.2

lemma pressure_lower (i : Fin (n+1)) (x : β × ℂ) : 1+T.re i x ≤ T.pressure i x :=
  le_add_of_nonneg_right (costHeight_nonneg _ _)

lemma pressure_pos (i : Fin (n+1)) (e : ℝ) :
    ∀ᶠ x in T.points 0 (T.active i e),0 ≤ T.re i x ∧ 1 ≤ T.pressure i x := by
  filter_upwards [((T.re_large i 0).eventually_ge_atTop 0).filter_mono (T.active_zone i e 0)] with x hx
  exact ⟨hx,(le_add_of_nonneg_right hx).trans (T.pressure_lower _ _)⟩

variable {T}

lemma PoleSmall.pressure {v : β × ℂ → ℝ} (h : T.PoleSmall i v) (hi : i < Fin.last n)
    (he : e ∈ Ioc (0:ℝ) 1) : ∃ D ≥ (0:ℝ),∀ᶠ x in T.points 0 (T.active i e),|v x| ≤ Real.exp (D*T.pressure i x) := by
  obtain ⟨N,h⟩ := h
  refine ⟨N+1,by positivity,?_⟩
  filter_upwards [(h 1 one_pos).filter_mono (T.active_annulus i 0 he),
    (T.here 0 (T.annulus i)).filter_mono (T.active_annulus i 0 he),T.pressure_pos i e] with x hx hv ht
  have hn : |x.2.im| ≠ 0 := by
    have hm := hv.1.2 _ hi
    change 1/4 ≤ |x.2.im| * _ at hm
    intro hz;rw [hz,zero_mul] at hm; norm_num at hm
  have hh : 1 ≤ |x.2.im|^N * Real.exp (N*costHeight i x.2) := by
    rw [costHeight,ite_eq_right hi.ne,Real.exp_nat_mul,Real.exp_log (by positivity),← mul_pow]
    refine one_le_pow₀ ?_
    rw [mul_add,mul_one,mul_inv_cancel₀ hn]
    linarith [abs_nonneg x.2.im]
  refine (spend_height (abs_nonneg _) hh hx).trans (Real.exp_le_exp.mpr ?_)
  unfold Moving.pressure
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) ht.1,costHeight_nonneg i x.2]

variable (T) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]

theorem freeze_priced (hr : ∀ z,L.Balanced bg z → F z = G (lowerPoint i z)) (hD : 0 ≤ D)
    (hh : ∀ᶠ x in T.points 0 (T.active i e),Bound G (lowerPoint i (T.point ord x))
      (Real.exp (-(D*T.pressure i x))) (Real.exp (C*T.pressure i x))) (N : ℕ) :
    ∃ r > 0,∃ E,∀ᶠ x in T.points 0 (T.active i e),
      L.FrozenAt bg i F (.holo G) N r (jetPrice i (T.point ord x) x.2 E) (T.point ord x) := by
  refine ⟨1,one_pos,|(N:ℝ)+1|+N*(N+1+D)+C,?_⟩
  filter_upwards [hh,T.pressure_pos i e] with x hb hp
  have ha := hb.hol _ (mem_closedBall_self (Real.exp_pos _).le)
  refine ⟨.of_forall fun _ w hw he => (hr w hw).trans (congrArg G he),ha.restrictScalars.contDiffAt,ha,rfl,?_,?_⟩
  · rw [jetPrice_mul (z := T.point ord x) hp.1]
    exact hb.exp_sum hD hp.2 le_rfl N
  change L.JetDamped _ _ _ (jetSize N (G-G) _)
  rw [sub_self]
  simpa [jetSize] using JetDamped.zero (L := L) (i := i) (z := T.point ord x) (r := 1)

end Hilbert16.Flags.Layout.Moving
