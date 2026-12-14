module

public import Hilbert16.Flags.ResponseCoupled

@[expose] public section

/-! Balance gives the modulus comparison for every relevant
cutoff from bounded displacements of the earlier scales. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Spectrum TrialSegment Implicit
variable {W V ι : Type}

open Layout Transfer Asymptotics
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  (L : Layout f l n) (b : Fin (n+1)) (x : β → Point n Y)

variable {L b x} {y : β → Point n Y} {bg : Fin (n+1) → Y → ℂ}

theorem Nearby.coupled (h : Nearby (b := b) (x := x) (m := m) y)
    (hx : ∀ᶠ t in m,L.Balanced bg (x t)) (hy : ∀ᶠ t in m,L.Balanced bg (y t))
    (hb : ∀ j,L.dep j → ∃ B, ∀ᶠ t in m, ‖bg j (x t).2 - bg j (y t).2‖ ≤ B) :
    Coupled L b x m y := by
  intro j hj _ hl
  obtain ⟨B,hb⟩ := hb j hj
  let w := fun k t => (L.coeff j k:ℂ) * ((x t).1 k - (y t).1 k)
  have ht (k) : ∃ C, ∀ᶠ t in m, ‖w k t‖ ≤ C := by
    by_cases hk : L.coeff j k = 0
    · exact ⟨0,.of_forall fun _ => by simp [w,hk]⟩
    obtain ⟨C,hc⟩ := h k ((L.coeff_le_child hk).trans_lt hl)
    refine ⟨‖(L.coeff j k:ℂ)‖ * C,?_⟩
    filter_upwards [hc] with t ht
    dsimp only [w]; rw [norm_mul,norm_sub_rev]
    exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)
  choose C ht using ht
  let g (z : Point n Y) := (∑ k,(L.coeff j k:ℂ)*z.1 k) + bg j z.2
  let D := (∑ k,C k) + B
  refine ⟨Real.exp D,Real.exp_pos _,?_⟩
  filter_upwards [hx,hy,hb,eventually_all.mpr ht] with t hx hy hb ht
  have he : g (x t) - g (y t) = (∑ k,w k t) + (bg j (x t).2 - bg j (y t).2) := by
    simp only [g,w,mul_sub,Finset.sum_sub_distrib]; abel
  have hh : ‖g (x t) - g (y t)‖ ≤ D := by
    rw [he]
    exact (norm_add_le ..).trans (add_le_add ((norm_sum_le ..).trans (Finset.sum_le_sum fun k _ => ht k)) hb)
  change ‖(x t).1 j‖ ≤ _ * ‖(y t).1 j‖
  rw [hx j hj,hy j hj,Complex.norm_exp,Complex.norm_exp,← Real.exp_add,Real.exp_le_exp]
  exact sub_le_iff_le_add.mp ((Complex.re_le_norm _).trans hh)

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J : Set Y}

theorem Nearby.of_compact (h : Nearby (b := b) (x := x) (m := m) y)
    (hx : ∀ᶠ t in m,L.Balanced bg (x t)) (hy : ∀ᶠ t in m,L.Balanced bg (y t))
    (hc : IsCompact J) (ha : ∀ j,L.dep j → AnalyticOnNhd ℂ (bg j) J)
    (ho : ∀ᶠ t in m, (x t).2 ∈ J ∧ (y t).2 ∈ J) : Coupled L b x m y := by
  refine h.coupled hx hy fun j hj => ?_
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn (ha j hj).continuousOn
  exact ⟨B+B,ho.mono fun _ hv => (norm_sub_le ..).trans (add_le_add (hB _ hv.1) (hB _ hv.2))⟩


end Hilbert16.Flags.Response
