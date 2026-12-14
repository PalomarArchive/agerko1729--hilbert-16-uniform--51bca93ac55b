module

public import Hilbert16.Flags.MaskSense
public import Hilbert16.Flags.Freezing.Fixed

@[expose] public section

/-! The differentiation threshold is independent of the row and
the order of the derivative at receding requests. -/

noncomputable section
open Function Filter Set Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer CauchyGreen Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {A B C M p : ℝ} {P : L.TargetFamily m B (Y := ι → ℂ)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
  {Q : β → Gaussian.Request ι d} {i : Fin (n+1)}
  {S : RowFormula n (ι → ℂ)} {F : Point n (ι → ℂ) → ℂ}
  [l.NeBot] (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  (hM : L.Fixed M) (hA : M ≤ A)
include hg hs hM hA

theorem active_site (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
    (hp : 2 ≤ p) (i : Fin (n+1)) {δ : ℝ} (he : δ ∈ Ioc (0:ℝ) 1) :
    ∃ H : Site L i P.point P.place (P.part A p i δ),Active H bg (lift y) := by
  obtain ⟨hu,hv⟩ := h.part_sizes ht hg hs hM hA hp he i
  have H : Site L i P.point P.place (P.part A p i δ) :=
    ⟨tendsto_atTop_mono (fun x => le_trans (le_add_of_nonneg_left zero_le_one)
      (le_add_of_nonneg_right (costHeight_nonneg i (P.place x)))) hu,
      h.priced_cost ht hg hs hM hA hp he one_pos i⟩
  refine ⟨H,?_,fun j hj => ⟨1+1/A,?_⟩,(ht.target_limit.congr' h.target).mono_left inf_le_left,hg⟩
  · filter_upwards [h.reach.filter_mono (show P.part A p i δ ≤ m from inf_le_left)] with x hx
    rw [hx.point];exact L.joint_balanced _ _ _
  have hpos : 0 < A := by linarith [hM.large]
  filter_upwards [hv j hj] with x hx
  exact hx.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (costHeight_nonneg _ _)) (by positivity)))

theorem RowFreezes.sense (h : L.RowFreezes bg y A i F S) (v : Point n (ι → ℂ)) :
    L.RowFreezes bg y A i (Response.sense L bg v F) (differentiated L i bg v S) := by
  intro β m d B C p P Q hP ht hp
  filter_upwards [h P hP ht hp,TestPath.small_parameters one_pos] with δ hh he
  obtain ⟨H,hH⟩ := active_site hg hs hM hA hP ht hp i he
  exact hH.sense v hh

end Hilbert16.Flags.Layout
