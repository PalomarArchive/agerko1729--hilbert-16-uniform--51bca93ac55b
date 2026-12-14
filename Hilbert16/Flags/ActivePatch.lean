module

public import Hilbert16.Flags.ActiveRows

@[expose] public section

/-! Incoming coefficients need estimates only in the
portion of the previous band outside the gluing contour. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion
variable {α : Type*} {β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p drift}
  {i : Fin (n+1)} {F : β × ℂ → ℂ}

lemma NearRow.fringe (hh : T.NearRow (prev i) F) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), T.PoleRegular (prev i) 0 (T.fringe i (3*ε)) F := by
  obtain ⟨δ,hd,h⟩ := ((TestPath.small_parameters one_pos).and hh).exists
  filter_upwards [TestPath.small_parameters (by linarith [hd.1] : 0 < δ/3)] with ε he
  have hu : 3*ε ∈ Ioc (0:ℝ) 1 := by constructor <;> linarith [he.1,he.2,hd.2]
  exact h.pole.restrict ((T.fringe_active i 0 hu).trans (T.active_mono _ _ hu hd (by linarith [he.2])))

variable [m.NeBot]
lemma NearRow.lower (hh : T.NearRow (prev i) F) (hi : i ≠ 0) (k : ℕ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), Subexponential (T.points k (T.collar i ε)) (T.re i) F := by
  filter_upwards [hh.fringe,TestPath.small_parameters (by norm_num : (0:ℝ)<1/4)] with ε hf he
  exact (hf.growth.restrict (T.later (Nat.zero_le k))).lower (prev_lt hi) (TestPath.full he) (T.collar_fringe hi k he)

theorem NearRow.patchable (hh : T.NearRow (prev i) F) (hi : i ≠ 0) : T.Patchable i F := by
  refine ⟨fun k => ?_,?_⟩
  · filter_upwards [hh.lower hi k,TestPath.small_parameters (by norm_num : (0:ℝ)<1/4)] with ε h he c hc
    obtain ⟨K,hK⟩ := h c hc
    refine ⟨K,?_⟩
    filter_upwards [hK,T.collar_size i k ε] with x hx hv
    have hu : T.re i x ≤ T.V i x := hv.2.2.trans (mul_le_of_le_one_left hv.1 (by linarith [he.2]))
    exact hx.trans (Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hu hc.le]))
  filter_upwards [hh.fringe] with ε hf k G he hg hs
  exact T.poles_fringe hi he hg (hf.restrict (T.later (Nat.zero_le k))) hs

end Hilbert16.Flags.Layout.Moving

namespace Hilbert16.Flags.Layout.TestPath
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  {D : L.TestPath a b A B U p drift} {i : Fin (n+1)} {F : ℂ → ℂ}

theorem patchable_of_moving (h : D.moving.Patchable i (F ∘ Prod.snd)) : D.Patchable i F := by
  refine ⟨?_,?_⟩
  · filter_upwards [h.growth 0] with ε he c hc
    obtain ⟨K,hK⟩ := he c hc
    obtain ⟨x,hx⟩ := (D.moving.fixed hK).exists
    exact ⟨K,hx⟩
  filter_upwards [h.extend] with ε hf G he hg hs
  obtain ⟨c,hc,K,hs⟩ := hs
  have ht := hf he hg.moving ⟨c,hc,K,D.moving_lift hs⟩
  obtain ⟨x,hx⟩ := ht.fixed.exists
  exact hx

end Hilbert16.Flags.Layout.TestPath
