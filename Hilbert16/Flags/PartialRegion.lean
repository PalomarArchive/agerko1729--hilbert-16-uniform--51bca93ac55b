module

public import Hilbert16.Flags.TrialCharts

@[expose] public section

/-! Active free scales remain holomorphic at
independently prescribed samples. -/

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

theorem TargetJets.active_free {δ : ℝ} (hd : δ ∈ Ioc (0:ℝ) 1) :
    ∀ᶠ x in P.part A p i δ,∀ j ≤ i,¬L.dep j → AnalyticAt ℂ (L.path (P.anchor x) (fun _ _ => 0) j) (P.place x) := by
  rcases m.eq_or_neBot with hm|hm
  · simp [part,hm]
  obtain ⟨_,U,_⟩ := h.fixedTest ht hg hs hM hA univ_mem 0 hp
  have he := (U.part i hd).mono_right (U.family.active_zone i δ 0)
  filter_upwards [he.eventually (U.family.here 0 (U.family.zone i)),U.same.filter_mono part_le] with x hx hu j hj hf
  let D := U.family.D x
  have hi : P.place x ∈ D.sector i := D.zone_sector i hx.1
  have hh := ((D.geo i).strip (P.place x).re (by linarith [hi.1]) (P.place x).im (D.strip_mem hi).2).2 j hj
  rw [point_re_im] at hh
  have hm : L.path (U.family.a x) (U.family.b x) j = L.path (P.anchor x) (fun _ _ => 0) j := by
    rw [hu.1]
    exact funext fun z => L.free_path_independent _ _ _ _ hf
  rwa [hm] at hh

end Hilbert16.Flags.Layout.TargetFamily
namespace Hilbert16.Flags.Layout
open Transfer
variable {α Y : Type} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  (bg : Fin (n+1) → Y → ℂ) {a : α} {z : ℂ} {y : Y} {i : Fin (n+1)}

lemma joint_lower (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) y)
    (hf : ∀ j ≤ i,¬L.dep j → AnalyticAt ℂ (L.path a (fun _ _ => 0) j) z) :
    AnalyticAt ℂ (lowerPoint i ∘ L.jointPoint bg a) (z,y) := by
  refine (AnalyticAt.pi fun j => ?_).prod analyticAt_snd
  by_cases hj : j ≤ i
  · simp only [ite_eq_left hj]
    exact (L.jointPath_analytic (fun k _ => hg k) (fun k hk => hf k (hk.trans hj))).cexp
  simp only [ite_eq_right hj];exact analyticAt_const

end Hilbert16.Flags.Layout


