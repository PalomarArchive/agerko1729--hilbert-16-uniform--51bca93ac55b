module

public import Hilbert16.Flags.IntermediateSolve
public import Hilbert16.Flags.PartialTrials

@[expose] public section

/-! Smoothness in all independent coordinates at the
selected intermediate solution. -/

noncomputable section
open Function Filter Set Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}

structure RowDisc (L : Layout f l n) (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℂ)
    (i : Fin (n+1)) (F : Point n (ι → ℂ) → ℂ) (S : RowFormula n (ι → ℂ)) (c : ℂ)
    (u : Point n (ι → ℂ)) (R : ℝ) (N : ℕ) : Prop where
  inside : ‖L.nearest bg w F u‖ < R
  zero : L.trialField bg w F u (L.nearest bg w F u) = 0
  trial : Implicit.Trial (L.trialField bg w F u) (DiscEstimate.gradient c⁻¹) (1/2) (Metric.closedBall 0 R)
  regular : ∀ t,‖t‖ ≤ R → ∃ r C,L.FrozenAt bg i F S N r C (L.trialPoint bg w u t)
  analytic : ∀ t,‖t‖ ≤ R → ∀ j,L.dep j → AnalyticAt ℂ (bg j) (L.trialPoint bg w u t).2

end Hilbert16.Flags.Layout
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

variable {w : ι → ℝ} {U V : Tree n (ι → ℂ) (n+1)} {c : ℂ}
  (hu : L.RowPivot y bg w U V c A) (hf : L.RowFreezes bg y A i (U.centerRow i) S)
  (hd : p ≤ (d:ℝ)) (hi : i < Fin.last n)
local notation "H" => (fun x : β => L.trialField bg (lift w) (U.centerRow i) (P.point x))
local notation "r" => P.discSize (d+3)
variable (hfar : Tendsto P.anchor m l)
include hu hf hd hi hfar

local notation "g" => L.nearest bg (lift w) (U.centerRow i)
local notation "K" => L.displacedField bg (lift w) (U.centerRow i)
local notation "Z" => P.point

theorem TargetJets.row_disc {D : ℕ} {a : ℝ} {Q' : β → Gaussian.Request ι D}
    (hj : P.TargetJets bg Q') (ht₀ : Gaussian.Request.Receding Q' y a m) (hm : P.Vanishes Q' y bg U.root (d+3)) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ N : ℕ,∀ᶠ x in P.part A p i δ,
      L.RowDisc bg (lift w) i (U.centerRow i) S c (Z x) (r x) N := by
  have hr : ∀ᶠ x in m,r x ≤ 1*|(Q x).place.im|^(d+3) :=
    h.place.mono fun _ h => by rw [h,one_mul];exact le_rfl
  let X := P.sweep bg (lift w) r
  have hX := h.sweep (lift w) hr
  have ht' := ht.sweep (lift w) hr
  have hx := hf X hX ht' (hp.trans (lt_add_one p).le)
  have he := ArcCenters.near_background hg (ht'.target_limit.congr' hX.target)
  obtain ⟨ε,hε,hf'⟩ := ((TestPath.small_parameters one_pos).and hx).exists
  filter_upwards [TestPath.small_parameters (half_pos hε.1),
    h.row_secant ht hg hs hM hA hp hu hf hd hi hfar,h.solve_row ht hg hs hM hA hp hu hf hd hi hfar hj ht₀ hm] with δ hδ hh hl N
  obtain ⟨a,_,b,hf'⟩ := hf' N
  have hs' := h.part_discs (i:=i) ht hg hs (lift w) hr hu.outer.pos hp (lt_add_one p) hd
    hδ.1.le (hδ.2.trans_lt (half_lt_self hε.1))
  have hj : ∀ᶠ x in discs (P.part A p i δ) r,
      (∃ a b,L.FrozenAt bg i (U.centerRow i) S N a b (L.shiftedInput bg (lift w) (Z x.1,x.2))) ∧
      ∀ j,L.dep j → AnalyticAt ℂ (bg j) (L.shiftedInput bg (lift w) (Z x.1,x.2)).2 := by
    filter_upwards [hf'.filter_mono hs',(h.sweep_point (lift w) hr).filter_mono (discs.mono_base part_le),
      he.filter_mono (discs.mono_base part_le)] with x hf hx hg
    change X.point x = L.shiftedInput bg (lift w) (Z x.1,x.2) at hx
    rw [← hx];exact ⟨⟨_,_,hf⟩,hg⟩
  filter_upwards [hh.trial hu.outer.profile.unit,hl.2,discs.every.mp hj] with x ht hs hg
  exact ⟨hs.1,hs.2.1,ht,fun t ht => (hg t ht).1,fun t ht => (hg t ht).2⟩

theorem TargetJets.smooth_row {D : ℕ} {a : ℝ} {Q' : β → Gaussian.Request ι D}
    (hj : P.TargetJets bg Q') (ht₀ : Gaussian.Request.Receding Q' y a m) (hm : P.Vanishes Q' y bg U.root (d+3)) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ N : ℕ,0 < N → ∀ᶠ x in P.part A p i δ,
      ContDiffAt ℝ N g (Z x) ∧ (∀ᶠ z in 𝓝 (Z x),K (z,g z) = 0) ∧
        ∃ e : ℂ ≃L[ℝ] ℂ,(e : ℂ →L[ℝ] ℂ) = fderiv ℝ (H x) (g (Z x)) ∧
          ‖(e.symm : ℂ →L[ℝ] ℂ)‖ ≤ 2*‖DiscEstimate.gradient c⁻¹‖ := by
  filter_upwards [h.row_disc ht hg hs hM hA hp hu hf hd hi hfar hj ht₀ hm] with δ hh N hN
  filter_upwards [hh N] with x hx
  refine nearest_smooth hN hx.inside hx.zero hx.trial (fun t ht => ?_)
  obtain ⟨_,_,hf⟩ := hx.regular t ht
  exact hf.perturbed (p:=(Z x,t)) (hx.analytic t ht)

end Hilbert16.Flags.Layout.TargetFamily
