module

public import Hilbert16.Flags.ResponseJunction
public import Hilbert16.Flags.ResponsePrice
public import Hilbert16.Flags.ResponseBalance

@[expose] public section

/-! The imaginary height on a turning collar or its
corresponding side pays for the allowed pole losses. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Spectrum TrialSegment Implicit
variable {W V ι : Type}

open Layout Transfer Asymptotics
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  (L : Layout f l n) (b : Fin (n+1)) (x : β → Point n Y)

variable {L b} {A B U p : ℝ} [m.NeBot] {T : L.Moving m A B U p}
  {e : Filter (β × ℂ)} (ord : β × ℂ → Y)
  (h : T.Border b e)

omit [m.NeBot] in
include h in
theorem borderHeight : Rate e (T.re b) 0 (fun z => |z.2.im|⁻¹) := by
  intro a ha
  filter_upwards [h.height 1 (neg_pos.mpr ha)] with z hz
  rw [pow_one] at hz
  have hi : 0 < |z.2.im| := pos_of_mul_pos_left (zero_lt_one.trans_le hz) (Real.exp_nonneg _)
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hi.le),← one_div,div_le_iff₀ hi,mul_comm]
  exact hz

variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y]
    {bg : Fin (n+1) → Y → ℂ} {i : Fin (n+1)} {J : Set Y} {P : Probe (Point n Y)}
    {F : Point n Y → ℂ} {H : RowFormula n Y} {z : P.I → Point n Y} {place : P.I → ℂ}

theorem Overlap.trial (ho : Overlap L b z P.l) (hi : i.val+1 = b.val) (hz : P.z = coord b ∘ z)
    (he : Nearby (b := b) (x := z) (m := P.l) P.point)
    (hq : ∀ᶠ w in P.l,L.Balanced bg (z w))
    (q : P.I → Point n Y) (v : Y) (hu : P.sample = fun w => L.trialPoint bg v (q w))
    (hc : IsCompact J) (ha : ∀ j,L.dep j → AnalyticOnNhd ℂ (bg j) J)
    (hv : ∀ᶠ w in P.l,(z w).2 ∈ J ∧ (P.point w).2 ∈ J)
    (hh : HeightBound P place)
    (hr : ∀ N, ∃ r > 0, ∃ C, ∀ᶠ j in P.l,
      L.FrozenAt bg i F H N r (jetPrice i (P.point j) (place j) C) (P.point j)) :
    P.Jets (fun j => F ∘ P.sample j) := by
  have hs := Sampling.trial L bg i P q v hu hc ha (hv.mono fun _ h => h.2) (fun j hj => by
    rw [hz]; exact ho.near_slow he (by omega))
  have ht := he.of_compact hq (hs.balanced.mono fun _ h => h.self_of_nhds) hc ha hv
  have hl := ho.near_lag z he ht hi hz
  have hp : ∀ᶠ t in P.l,0 ≤ height i (P.point t) :=
    (ho.near_size he (show i < b by omega)).mono fun _ h => (half_pos h.1).le.trans h.2.1
  exact (hl.measured hh hp hr).jets hs

end Hilbert16.Flags.Response
