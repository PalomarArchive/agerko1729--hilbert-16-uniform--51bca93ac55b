module

public import Hilbert16.Transfer.Freeze.Hol
public import Hilbert16.Flags.Freezing.Compensation

@[expose] public section

/-! A complex majorant on the balls of an active zone gives the
frozen derivative estimates of an optimally truncated column. -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Layout
open Transfer AnalyticSeries
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p)
  {ord : β × ℂ → Y} {i j : Fin (n+1)} {s : Option (Fin (n+1))} {e D K δ C : ℝ}
  {bg : Fin (n+1) → Y → ℂ} {F : Point n Y → ℂ} {V : Point n Y → ℝ} {W : ℕ → Point n Y → ℂ}

def RowFormula.gated (j : Fin (n+1)) (s : Option (Fin (n+1))) (δ : ℝ)
    (V : Point n Y → ℝ) (W : ℕ → Point n Y → ℂ) : RowFormula n Y :=
  ⟨Gevrey.realize V W,fun z => Gevrey.freeze (δ * compensated j s z) W⟩

variable [m.NeBot] [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]

theorem Moving.freeze_cutoff (hj : L.dep j) (ho : i < j) (hl : L.child j ≤ i) (hs : ∀ k ∈ s,k ≤ i)
    (hδ : 0 < δ) (hK : 0 ≤ K) (hk : K*δ ≤ 1/4) (hC : 0 ≤ C)
    (hr : ∀ᶠ v in T.halo ord i e,∀ w,L.Balanced bg w → lowerPoint i w = v.2 → F w = Gevrey.realize V W v.2)
    (he : ∀ᶠ x in T.points 0 (T.active i e),V (lowerPoint i (T.point ord x)) = δ * compensated j s (T.point ord x))
    (hw : ∀ᶠ v in T.halo ord i e,∀ k < Gevrey.upper δ (compensated j s (T.point ord v.1)),
      AnalyticAt ℂ (W k) v.2 ∧ ‖W k v.2‖ ≤ Gevrey.major C (K/compensated j s (T.point ord v.1)) k)
    (N : ℕ) (hv : ∀ᶠ x in T.points 0 (T.active i e),ContDiffAt ℝ N V (lowerPoint i (T.point ord x)) ∧
      ∀ k,1 ≤ k → k ≤ N → ‖iteratedFDeriv ℝ k V (lowerPoint i (T.point ord x))‖ ≤ Real.exp (D*(1+T.re i x))) :
    ∃ r > 0,∃ E,∀ᶠ x in T.points 0 (T.active i e),L.FrozenAt bg i F (.gated j s δ V W) N r E (T.point ord x) := by
  obtain ⟨b,hb,hh⟩ := Gevrey.freeze_jet N
  let M := max D ((N:ℝ)*(N+1+1))
  have hM : 0 ≤ M := le_trans (by positivity) (le_max_right _ _)
  let E := |b| + (N+1)*M + |C|
  refine ⟨δ/16,by positivity,E,?_⟩
  have h1 := (T.compensation ord i 0 hδ 8).filter_mono (T.active_zone i e 0)
  have h2 := (T.compensation ord i 0 (show 0 < δ/16 by positivity) E).filter_mono (T.active_zone i e 0)
  filter_upwards [h1,h2,T.halo_nhds hr,he,(T.halo_iff _ _ _).mp hw,hv] with x h1 h2 hr he hw hv
  let z := T.point ord x
  let y := lowerPoint i z
  let X := compensated j s z
  let u := 1+T.re i x
  have hu : 1 ≤ u := le_add_of_nonneg_right h1.nonneg
  have hu' : 0 ≤ u := zero_le_one.trans hu
  have O : Gevrey.Order K δ X := ⟨hδ,hK,hk,(le_mul_of_one_le_right (by norm_num) hu).trans
    (h1.dominates j s hj ho hl hs).2⟩
  have hW (k) (hk : k < Gevrey.upper δ X) : Bound (W k) y (Real.exp (-T.re i x)) (Gevrey.major C (K/X) k) :=
    ⟨fun v h => (hw v h k hk).1,fun v h => (hw v h k hk).2⟩
  have ha k hk := (hW k hk).hol _ (mem_closedBall_self (Real.exp_pos _).le)
  have hc k (hk : k < Gevrey.upper δ X) : ContDiffAt ℝ N (W k) y := (ha k hk).restrictScalars.contDiffAt
  let H := Real.exp (M*u)
  have hH : 1 ≤ H := Real.one_le_exp (mul_nonneg hM hu')
  have hR : Real.exp (-(1*u)) ≤ Real.exp (-T.re i x) := Real.exp_le_exp.mpr (by unfold u; linarith)
  have hJ := hh O he hC hv.1 hH (fun k h h' => (hv.2 k h h').trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) hu'))) hc
    (fun k hk a h => ((hW k hk).exp_jet zero_le_one hu hR h).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) hu'))
      ((hW k hk).nonneg (Real.exp_pos _).le)))
  have hG : b*H^(N+1)*C ≤ Real.exp (E*u) := by
    unfold E H
    rw [add_mul,add_mul _ _ u,Real.exp_add,Real.exp_add,mul_assoc ((N:ℝ)+1),← Nat.cast_add_one,Real.exp_nat_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (Gevrey.constant_exp b hu) (by positivity))
      (Gevrey.constant_exp C hu) hC (by positivity)
  refine ⟨hr,Gevrey.smooth hv.1 (he.trans_lt O.right) hc,Gevrey.freeze_hol O.right.le ha,?_,hJ.1.trans hG,?_⟩
  · change Gevrey.realize V W y = Gevrey.freeze (δ*X) W y
    rw [← he]; rfl
  change L.JetDamped i z _ (Gevrey.jetSum N (Gevrey.realize V W-Gevrey.freeze (δ*X) W) y)
  rw [← he]
  refine .cutoff j s hj ho hl hs (hJ.2.trans ((mul_le_mul_of_nonneg_right hG (Real.exp_pos _).le).trans ?_))
  rw [← Real.exp_add,Real.exp_le_exp]
  have hh : E*u ≤ δ/16*X := (h2.dominates j s hj ho hl hs).2
  change E*u + -(δ/8)*X ≤ -(δ/16)*X
  linarith

end Hilbert16.Flags.Layout
