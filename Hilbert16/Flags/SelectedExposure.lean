module

public import Hilbert16.Flags.TrialExposure
public import Hilbert16.Flags.SmoothIntermediate

@[expose] public section

/-! Exposing all jets at the selected transverse input. -/

noncomputable section
open Function Filter Set Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Complexify Transfer CauchyGreen
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {A B C M p : ℝ} {P : L.TargetFamily m B (Y := ι → ℂ)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
  {Q : β → Gaussian.Request ι d} {i : Fin (n+1)}
  {S : RowFormula n (ι → ℂ)} {F : Point n (ι → ℂ) → ℂ}
  [l.NeBot] (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  (hM : L.Fixed M) (hA : M ≤ A) (hp : 2 ≤ p)
include h ht hg hs hM hA hp

variable (w : ι → ℂ) (hf : L.RowFreezes bg y A i F S)
    (hd : p ≤ (d:ℝ)) (s : β → ℂ)
local notation "r" => P.discSize (d+3)
local notation "X" => P.sweep bg w r
local notation "Z" => fun x => L.trialPoint bg w (P.point x) (s x)
include hf hd

theorem TargetJets.select_exposed (hr : ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ᶠ x in P.part A p i δ,‖s x‖ ≤ r x) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ N,L.Exposure (P.part A p i δ) bg (lift y) i F S P.anchor P.place Z N := by
  have he : ∀ᶠ x in m,r x ≤ 1*|(Q x).place.im|^(d+3) :=
    h.place.mono fun _ h => by rw [h,one_mul];exact le_rfl
  have hX := h.sweep w he
  have hh := hX.exposure (ht.sweep w he) hg hs hM hA (hp.trans (lt_add_one p).le) hf
  obtain ⟨ε,hε,hh⟩ := ((TestPath.small_parameters one_pos).and hh).exists
  filter_upwards [hr,TestPath.small_parameters (half_pos hε.1)] with δ hr hδ N
  have hu := h.part_discs (i:=i) (A:=A) ht hg hs w he (by linarith [hM.large]) hp (lt_add_one p) hd
    hδ.1.le (hδ.2.trans_lt (half_lt_self hε.1))
  have hx := (discs.select hr).mono_right hu
  have hy := (hx.mono_right part_le).eventually (h.sweep_point w he)
  exact (hh N).select hx hy

end Hilbert16.Flags.Layout.TargetFamily


