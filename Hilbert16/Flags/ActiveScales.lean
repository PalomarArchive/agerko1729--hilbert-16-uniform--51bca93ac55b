module

public import Hilbert16.Flags.AnalyticExpJets
public import Hilbert16.Flags.FreezeSite
public import Hilbert16.Flags.PartialRegion

@[expose] public section

/-! Real jets of the exposed free scales on an
active region with independent ordinary targets. -/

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

variable {δ : ℝ} (he : δ ∈ Ioc (0:ℝ) 1) {j : Fin (n+1)} (hj : j ≤ i) (hf : ¬ L.dep j)
local notation "e" => P.part A p i δ
local notation "V" => overhead i P.point P.place
local notation "b₀" => (fun _ _ => (0:ℂ))
include he hj hf

lemma TargetJets.free_strip : ∀ᶠ x in e, P.place x ∈ L.angularStrip (P.anchor x) b₀ j B 2 := by
  rcases m.eq_or_neBot with hm|hm
  · simp [part,hm]
  obtain ⟨_,U,_⟩ := h.fixedTest ht hg hs hM hA univ_mem 0 hp
  let T := U.family
  have hu := (U.part i he).mono_right ((T.active_zone i δ 0).trans (T.zone_le hj 0))
  filter_upwards [hu.eventually (T.here 0 (T.zone j)),U.same.filter_mono part_le,P.lower.filter_mono part_le] with x hx hu hl
  let D := T.D x
  have hh := D.strip_mem (D.zone_sector j hx.1)
  have hh' : |(P.place x).im| ≤ 2/L.rate (U.family.a x) (U.family.b x) j (P.place x).re := hh.2
  have h₀ : L.realPath (U.family.a x) (U.family.b x) j = L.realPath (P.anchor x) b₀ j := by
    rw [hu.1]
    exact funext fun z => congrArg Complex.re (L.free_path_independent _ _ _ _ hf)
  unfold rate at hh'
  rw [h₀] at hh'
  exact ⟨hl,hh'⟩

theorem TargetJets.active_scales (N : ℕ) :
    ExpJets e V N (fun x => Complex.exp ∘ L.path (P.anchor x) b₀ j) P.place := by
  have ha := h.active_free (i:=i) ht hg hs hM hA hp he
  have hb := h.free_strip ht hg hs hM hA hp he hj hf
  have hc : L.Holo B 0 b₀ := ⟨fun _ _ _ _ => analyticAt_const,by simp,by simp,by simp⟩
  have h₀ : 0 < A := by linarith [hM.large]
  let C := 1+1/A
  have hC : 0 ≤ C := by unfold C; positivity
  obtain ⟨hu,hv⟩ := h.part_sizes ht hg hs hM hA hp he i
  obtain ⟨K,_,hh⟩ := P.front_estimate 0 2 0 (le_refl j)
  refine ⟨ha.mono (fun _ h => (h j hj hf).cexp.restrictScalars.contDiffAt),fun k _ => ⟨2*(C+1),?_⟩⟩
  have h₁ := (P.front_scale_estimate 0 2 k (le_refl j)).filter_mono
    (show e ≤ m from part_le)
  filter_upwards [ha,hb,h₁,(hh 1 one_pos).filter_mono part_le,hv j hj,hu.eventually_ge_atTop 0]
    with x ha hb h₁ hh hv hu
  have ht := (hh _ hc hb).real_error
  have hv' : (L.path (P.anchor x) b₀ j (P.place x)).re ≤ C*expense i (P.point x) := by
    change ‖Complex.exp (L.path (P.anchor x) (P.background x) j (P.place x))‖ ≤ _ at hv
    rw [Complex.norm_exp,Real.exp_le_exp,L.free_path_independent _ _ b₀ _ hf] at hv
    exact hv
  have hs : 1 ≤ expense i (P.point x) := by unfold expense;linarith
  have ho : expense i (P.point x) ≤ V x := le_add_of_nonneg_right (costHeight_nonneg _ _)
  refine ((ExpJets.real_complex (ha j hj hf).cexp k).trans (h₁ _ hc hb)).trans (Real.exp_le_exp.mpr ?_)
  nlinarith only [hs,ho,hv',(abs_le.mp ht).1,mul_le_mul_of_nonneg_left ho hC]

end Hilbert16.Flags.Layout.TargetFamily
