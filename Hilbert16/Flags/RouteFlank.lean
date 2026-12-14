module

public import Hilbert16.Flags.MovingRoute
public import Hilbert16.Flags.Flank

@[expose] public section

/-! Excluded siblings on receding collars and the normalized surviving child. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Gluing
variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k d : ℕ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
  {Y : Type} [Zero Y] {R : β → TestPath.Bands Y} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
  (W : Fin (n+1) → β × ℂ → ℂ)


variable {T W} {s : ℝ}
theorem Cut.lower (h : T.Cut W R i w t I) (hs : s ∈ I) (hle : s ≤ t) : T.Cut W R i w s I :=
  ⟨hs,fun k b hb hu => h.pick k b hb (hu.trans hle),h.next,
    fun hi b hb hu => h.earlier hi b hb (hu.trans_le hle),
    fun hi b hb hu => h.zero hi b hb (hu.trans_le hle)⟩

variable [m.NeBot]
  (hg : T.Passable R i k w G) (hb : T.Cut W R i w t I) (h : T.Selections W R) (hW : T.Weights W)
include hg hb h hW

theorem Passable.flank_damped (hi : i ≠ 0) (hs : s ∈ I) (ht : s < t) :
    Decays (T.flank i (k+3*I.card+3)) (T.V i) (child R w s) := by
  obtain ⟨ε,he,hp⟩ := ((TestPath.small_parameters one_pos).and
    (hg.follow_weight hi (hb.lower hs ht.le) h hW)).exists
  have hf := hp.ray_flat h hW (hb.earlier hi _ hs ht)
  obtain ⟨a,ha,C,hc⟩ := hp.regular.decays hi hf
  let j := k+3*I.card+3
  have hv := (T.flank_le i j).trans (T.sectors j i)
  refine ⟨a,ha,C,?_⟩
  filter_upwards [hc.filter_mono hv,T.flank_patch i j he (F := child R w s) (G := weight (W i) s * G)] with x hx he
  rwa [he] at hx

omit hb
variable {μ : Fin (n+1) → ℝ} {c c' : ℂ}

theorem Route.flank_child (hl : T.Route W R μ c c' i w d) (hi : i ≠ 0) :
    Tendsto (products W μ (prev i) * child R w (μ i)) (T.flank i (k+d)) (𝓝 c) := by
  cases hl with
  | terminal => exact (hi rfl).elim
  | step i w I hi hb d ht =>
    obtain ⟨ε,he,hP⟩ := ((TestPath.small_parameters one_pos).and (hg.follow_weight hi hb h hW)).exists
    have hm := (ht.normalized h hW hP).2
    rw [show k+(3*I.card+1+d) = k+3*I.card+1+d by omega]
    refine (hm.mono_left ((T.flank_le i _).trans ((T.sectors _ i).trans (sector_in_core hi)))).congr' ?_
    exact EventuallyEq.mul .rfl (T.flank_patch _ _ he)



end Hilbert16.Flags.Layout.Moving
