module

public import Hilbert16.Transfer.Freeze.Affine
public import Hilbert16.Transfer.Gevrey.RadiusJets
public import Hilbert16.Flags.Freezing.Uniform

@[expose] public section

/-! Freezing at the modulus of a faster dependent scale. -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Layout
open Transfer AnalyticSeries
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p}
  {ord : β × ℂ → Y} {i j : Fin (n+1)} {e δ : ℝ}
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {c : Fin (n+1) → ℝ} {g : Y → ℂ}

def depRadius (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) (j) (δ : ℝ) (z : Point n Y) :=
  δ*‖L.depScale bg j z‖

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]

namespace Moving
variable [m.NeBot] (h : T.Inputs bg J K ord) (e : ℝ)
include h

lemma Inputs.exp_jets (hA : 0 < A) (hc : ∀ j,c j ≠ 0 → j ≤ i) (hg : AnalyticOnNhd ℂ g J) (N : ℕ) :
    ∃ D,∀ᶠ x in T.points 0 (T.active i e),
      ContDiffAt ℝ N (fun w => Real.exp (affineValue c g w).re) (lowerPoint i (T.point ord x)) ∧
      ∀ k ≤ N,‖iteratedFDeriv ℝ k (fun w => Real.exp (affineValue c g w).re) (lowerPoint i (T.point ord x))‖ ≤
        Real.exp (D*(1+T.re i x)) := by
  obtain ⟨D,_,hd⟩ := h.halo_affine i e hA hc hg
  obtain ⟨M,hM⟩ := Gevrey.radius_jets (E := Point n Y) N D
  have ha := ((h.affine_change i e hc hg).gap (T.halo_large ord i e)).norm
  rw [norm_zero] at ha
  refine ⟨M,?_⟩
  filter_upwards [(T.halo_iff ord i e).mp (hd.and (ha.eventually (eventually_le_nhds one_pos))),
    ((T.re_large i 0).eventually_ge_atTop 0).filter_mono (T.active_zone i e 0)] with x hx hp
  have hh := (hx _ (mem_closedBall_self (Real.exp_pos _).le)).1
  refine hM (r := Real.exp (-T.re i x)) hh.1 (by linarith) (Real.exp_le_exp.mpr (by linarith))
    ((le_abs_self _).trans hh.2) ⟨fun w hw => (hx w hw).1.1.sub analyticAt_const,fun w hw => ?_⟩
  rw [affine_lower hc]
  exact (hx w hw).2

lemma Inputs.radius_jets (hA : 0 < A) (hc : L.child j ≤ i) (hg : AnalyticOnNhd ℂ (bg j) J)
    (hδ : 0 < δ) (N : ℕ) :
    ∃ D,∀ᶠ x in T.points 0 (T.active i e),
      ContDiffAt ℝ N (L.depRadius bg j δ) (lowerPoint i (T.point ord x)) ∧
      ∀ k ≤ N,‖iteratedFDeriv ℝ k (L.depRadius bg j δ) (lowerPoint i (T.point ord x))‖ ≤ Real.exp (D*(1+T.re i x)) := by
  let a := fun y => (Real.log δ:ℂ)+bg j y
  have he : L.depRadius bg j δ = fun w => Real.exp (affineValue (L.coeff j) a w).re := by
    funext w
    unfold depRadius depScale depLog affineValue a
    rw [Complex.norm_exp,add_left_comm _ (↑(Real.log δ):ℂ),Complex.add_re (↑(Real.log δ):ℂ),
      Complex.ofReal_re,Real.exp_add,Real.exp_log hδ]
  rw [he]
  exact h.exp_jets e hA (fun _ ht => (L.coeff_le_child ht).trans hc)
    (fun y hy => analyticAt_const.add (hg y hy)) N

end Moving

variable {M C D : ℝ} {F : Point n Y → ℂ} {W : ℕ → Point n Y → ℂ}

theorem FreezingOn.gated (hM : 0 < M) (hj : L.dep j) (ho : i < j) (hc : L.child j ≤ i)
    (hg : AnalyticOnNhd ℂ (bg j) J) (hδ : 0 < δ) (hD : 0 ≤ D) (hd : D*δ ≤ 1/4) (hC : 0 ≤ C)
    (hr : ∀ z,L.Balanced bg z → F z = Gevrey.realize (L.depRadius bg j δ) W (lowerPoint i z))
    (hw : ∀ {β : Type} {m : Filter β} [m.NeBot] {A B U p : ℝ} (T : L.Moving m A B U p)
      {ord : β × ℂ → Y} {K : Set Y},M ≤ A → T.Inputs bg J K ord → ∀ᶠ e in 𝓝[>] (0:ℝ),
      ∀ᶠ v in T.halo ord i e,∀ k,AnalyticAt ℂ (W k) v.2 ∧ ‖W k v.2‖ ≤ Gevrey.major C (D/‖T.Z j v.1‖) k) :
    L.FreezingOn M bg J i F := by
  refine ⟨.gated j none δ (L.depRadius bg j δ) W,fun _ _ => rfl,?_⟩
  intro A hA β m _ B U p T ord K h
  filter_upwards [hw T hA h] with e hw N
  obtain ⟨E,hE⟩ := h.radius_jets e (hM.trans_le hA) hc hg hδ N
  apply T.Frozen_price
  refine T.freeze_cutoff (D := E) hj ho hc (by simp) hδ hD hd hC
    (.of_forall fun _ w hb he => (hr w hb).trans (congrArg _ he)) ?_ ?_ N
    (hE.mono fun _ hx => ⟨hx.1,fun k _ => hx.2 k⟩)
  · filter_upwards [h.active_balanced i e] with x hx
    rw [depRadius,hx.depScale hj hc]
    simp [compensated]
  filter_upwards [hw] with v hv k _
  simpa only [compensated,Option.elim_none,mul_one,Moving.point] using hv k

end Hilbert16.Flags.Layout
