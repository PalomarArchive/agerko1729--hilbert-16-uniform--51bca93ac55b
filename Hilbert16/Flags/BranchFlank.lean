module

public import Hilbert16.Flags.Flank

@[expose] public section

/-! After excluding an earlier sibling, its raw value is flat to
every current exponential order near the moving side of the band. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion
variable {α β : Type*} {l : Filter α} {m : Filter β} [m.NeBot] {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p drift}
  {i : Fin (n+1)} {k d : ℕ} {G : β × ℂ → ℂ}
  {Y : Type} [Zero Y] {R : β → TestPath.Bands Y} {s t : ℝ} {I : Finset ℝ} {w : List ℝ}
  (hg : T.Passable R i k w G) (hb : T.Budget R i w t I) (h : T.Expands R)
include hg hb h

theorem Passable.flank_earlier [Driven drift] (hi : i ≠ 0) (hs : s ∈ I) (ht : s < t) :
    Decays (T.flank i (k+3*I.card+3)) (T.V i) (child R w s) := by
  obtain ⟨ε,he,hp⟩ := ((TestPath.small_parameters one_pos).and
    (hg.advance_eventually hi (hb.lower hs ht.le) h)).exists
  have hf := hp.flat h (hb.earlier hi _ hs ht)
  obtain ⟨a,ha,C,hc⟩ := hp.regular.decays hi hf
  let j := k+3*I.card+3
  have hv := (T.flank_le i j).trans (T.sectors j i)
  refine ⟨a,ha,C,?_⟩
  filter_upwards [hc.filter_mono hv,T.flank_patch i j he (F := child R w s) (G := weight (T.Z i) s * G)] with x hx he
  rwa [he] at hx

theorem Passable.flank_arbitrary [Driven drift] (hi : i ≠ 0) (hs : s ∈ I) (ht : s < t) (r : ℝ) :
    Expansion.Estimate (T.flank i (k+3*I.card+3)) (T.re i) (weight (T.Z i) (-s) * child R w s) r := by
  have hf := T.flank_decay (hg.flank_earlier hb h hi hs ht) (r-s)
  have hu : Expansion.Estimate (T.flank i (k+3*I.card+3)) (T.re i) (weight (T.Z i) (-s)) s :=
    weight_bound (Eventually.of_forall fun _ => le_rfl)
  simpa only [add_sub_cancel] using hu.mul hf

theorem Passable.collar_arbitrary [Driven drift] (hs : s ∈ I) (ht : s < t) (r : ℝ) (hr : s < r) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), Expansion.Estimate (T.points (k+3*I.card+3) (T.collar i ε)) (T.re i)
      (weight (T.Z i) (-s) * child R w s) r := by
  let j := k+3*I.card
  have ha := (hg.later (show k ≤ j by unfold j; omega)).earlier hb h hs ht (hg.isolate (hb.lower hs ht.le) h)
  filter_upwards [Collars.earlier ha hr] with ε hh
  obtain ⟨c,hc,C,hC⟩ := hh
  refine ⟨C,?_⟩
  filter_upwards [hC,(T.v_large i (j+3) _).eventually_ge_atTop 0] with x hx hv
  change ‖(weight (T.Z i) (r-s) * child R w s) x‖ ≤ Real.exp (C-c*T.V i x) at hx
  rw [Pi.mul_apply,norm_mul,norm_weight] at hx ⊢
  have he := mul_le_mul_of_nonneg_left hx (Real.exp_nonneg (-r * T.re i x))
  rw [← mul_assoc,← Real.exp_add,← Real.exp_add] at he
  change Real.exp (-s * T.re i x) * _ ≤ _
  rw [show -r * T.re i x + (r-s) * (T.Z i x).re = -s * T.re i x by unfold re; ring] at he
  exact he.trans (Real.exp_le_exp.mpr (by linarith [mul_nonneg hc.le hv]))

omit hb
variable {μ : Fin (n+1) → ℝ} {c c' : ℂ}

theorem Leaf.flank_child [Driven drift] (hl : T.Leaf R μ c c' i w d) (hi : i ≠ 0) :
    Tendsto (T.factors μ (prev i) * child R w (μ i)) (T.flank i (k+d)) (𝓝 c) := by
  cases hl with
  | terminal => exact (hi rfl).elim
  | step i w I hi hb d ht =>
    obtain ⟨ε,he,hP⟩ := ((TestPath.small_parameters one_pos).and (hg.advance_eventually hi hb h)).exists
    have hm := (ht.normalized h hP).2
    rw [show k+(3*I.card+1+d) = k+3*I.card+1+d by omega]
    refine (hm.mono_left ((T.flank_le i _).trans ((T.sectors _ i).trans (sector_in_core hi)))).congr' ?_
    exact EventuallyEq.mul .rfl (T.flank_patch _ _ he)

end Hilbert16.Flags.Layout.Moving
