module

public import Hilbert16.Flags.RecedingJets
public import Hilbert16.Flags.ArcDiscs

@[expose] public section

/-! Receding derivatives of the ordinary path
and its seed perturbation. -/

noncomputable section
open Function Set Filter Topology Metric Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)

variable {P bg w F φ} {v : β → ℝ} {d : ℕ}
  {c : ℝ} [l.NeBot] {W₀ : Filter (Point n (ι → ℂ))}
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (hp : L.PivotProfile y bg (lift w) F c W₀) (hi : L.incoming y bg F)
  (ha : P.Data φ) (hv : Tendsto v m (𝓝 0))
local notation "H" => P.equation bg w F φ



local notation "z" => P.atHeight v
variable (hb : P.Around φ) (N : ℕ)
include ha hv

omit [l.NeBot] in
include hb in
lemma Data.original_jets : RecedingJets m (lift y) N φ z := by
  have h₁ : Tendsto (fun x => dist (z x) (P.u x:ℂ)) m (𝓝 0) := by
    have ht := hv.abs
    rw [abs_zero] at ht
    exact ht.congr' (.of_forall fun _ => by simp [atHeight,Flags.point,dist_eq_norm])
  have ht : Tendsto (fun x => φ x (P.u x)) m (𝓝 (lift y)) := by
    have h : Continuous (Complexify.lift (I:=ι)) := by unfold Complexify.lift;fun_prop
    exact (h.continuousAt.tendsto.comp P.near).congr' (ha.center.mono fun _ h => h.symm)
  have hh := hb.transport h₁ 0 (by simpa only [iteratedDeriv_zero] using ht)
  simp only [iteratedDeriv_zero] at hh
  refine ⟨(hb.regular hv).mono (fun _ h => h.restrictScalars.contDiffAt),hh,fun k hk _ => ?_⟩
  have hu := (hb.transport h₁ k (ha.negligible k hk)).norm
  rw [norm_zero] at hu
  exact squeeze_zero' (.of_forall fun _ => norm_nonneg _) ((hb.regular hv).mono fun _ h => ExpJets.real_complex h k) hu

include hg hs hp hi in
lemma Data.seed_recedes (d : ℕ) : RecedingJets m 0 N (fun x => seed (H x) d) z := by
  refine ⟨?_,ha.seed_limit hg hs hp hi hv d,fun k _ _ => ha.seed_jets hg hs hp hi hv d k⟩
  filter_upwards [(ha.vertical hg hs hp hi hv).real] with x hx
  rw [seed_field]
  exact (Vertical.analytic _ _ _ hx).contDiffAt

omit [l.NeBot] ha hv in
lemma prolong_jets {σ : β → ℂ → ℂ} (h : RecedingJets m (lift y) N φ z)
    (ht : RecedingJets m 0 N σ z) (w : ι → ℝ) :
    RecedingJets m (lift y) N (fun x => prolong (φ x) (lift w) (σ x)) z := by
  let J := fun t : ℂ => t • lift w
  have ha : ContDiffAt ℝ N J 0 := by unfold J;fun_prop
  have hh := h.add (ht.comp ha)
  rw [show J 0 = 0 by simp [J],add_zero] at hh
  exact hh

include hg hs hp hi hb in
theorem Data.provision_recedes (d : ℕ) : RecedingJets m (lift y) N (P.provision bg w F φ d) z :=
  prolong_jets N (ha.original_jets hv hb N) (ha.seed_recedes hg hs hp hi hv N d) w

include hg hs hp hi hb in
theorem Data.provision_bg (d : ℕ) {i : Fin (n+1)} (hj : L.dep i) :
    RecedingJets m (bg i (lift y)) N (fun x => bg i ∘ P.provision bg w F φ d x) z :=
  (ha.provision_recedes hg hs hp hi hv hb N d).comp (hg i hj).restrictScalars.contDiffAt

end Hilbert16.Flags.Layout.ArcCenters

