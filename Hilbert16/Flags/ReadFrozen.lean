module

public import Hilbert16.Flags.BalancedJets
public import Hilbert16.Flags.Drifting.Norm

@[expose] public section

/-! A holomorphic change of variables in the active
coordinates transmits a frozen defect with the usual
finite jet bound. -/

noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.Layout
open Transfer CauchyGreen
variable {α E Y : Type} {l : Filter α} {f : Frame α} {n N : ℕ} {L : Layout f l n}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {i : Fin (n+1)} {bg : Fin (n+1) → Y → ℂ} {F : Point n Y → ℂ} {S : RowFormula n Y}
  {r C H : ℝ} {q : E → Point n Y} {x : E}

omit [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y] in
lemma le_jetSize {k : ℕ} (hk : k ≤ N) (G : Point n Y → ℂ) (z : Point n Y) :
    ‖iteratedFDeriv ℝ k G z‖ ≤ jetSize N G z :=
  Finset.single_le_sum (f:=fun j => ‖iteratedFDeriv ℝ j G z‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ Y] in
lemma FrozenAt.read (h : L.FrozenAt bg i F S N r C (q x)) (hq : ContinuousAt (lowerPoint i ∘ q) x)
    (hb : ∀ᶠ t in 𝓝 x,L.Balanced bg (q t)) :
    F ∘ q =ᶠ[𝓝 x] S.live ∘ lowerPoint i ∘ q := by
  filter_upwards [hq.eventually h.reads,hb] with t ht hb
  exact ht _ hb rfl

omit [IsScalarTower ℝ ℂ Y] in
lemma FrozenAt.regular (h : L.FrozenAt bg i F S N r C (q x)) (hq : ContDiffAt ℝ N (lowerPoint i ∘ q) x)
    (hb : ∀ᶠ t in 𝓝 x,L.Balanced bg (q t)) : ContDiffAt ℝ N (F ∘ q) x :=
  (h.smooth.comp x hq).congr_of_eventuallyEq (h.read hq.continuousAt hb)

lemma FrozenAt.response_jet (h : L.FrozenAt bg i F S N r C (q x)) (hq : ContDiffAt ℝ N (lowerPoint i ∘ q) x)
    (hb : ∀ᶠ t in 𝓝 x,L.Balanced bg (q t)) (hH : 1 ≤ H)
    (hs : ∀ k ≤ N,‖iteratedFDeriv ℝ k (lowerPoint i ∘ q) x‖ ≤ H) {k : ℕ} (hk : k ≤ N) :
    ‖iteratedFDeriv ℝ k (F ∘ q - S.frozen (q x) ∘ lowerPoint i ∘ q) x‖ ≤
      (k.factorial:ℝ) * jetSize N (S.live-S.frozen (q x)) (lowerPoint i (q x)) * H^k := by
  have he : F ∘ q - S.frozen (q x) ∘ lowerPoint i ∘ q =ᶠ[𝓝 x]
      (S.live-S.frozen (q x)) ∘ (lowerPoint i ∘ q) := (h.read hq.continuousAt hb).sub .rfl
  rw [(he.iteratedFDeriv ℝ k).eq_of_nhds]
  exact Gevrey.jet_comp hq (h.smooth.sub h.hol.restrictScalars.contDiffAt) hk
    (fun j hj hh => (hs j (hh.trans hk)).trans (by simpa using pow_le_pow_right₀ hH hj))
    (fun j hj => le_jetSize (hj.trans hk) _ _)

lemma dbar_size {G : ℂ → ℂ} {z : ℂ} (hg : ContDiffAt ℝ 2 G z) :
    jetNorm (dbar G) z ≤ ‖iteratedFDeriv ℝ 1 G z‖ + ‖iteratedFDeriv ℝ 2 G z‖ := by
  rw [jetNorm,norm_iteratedFDeriv_one]
  refine add_le_add (norm_dbar _ _) (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_)
  change ‖direction v (dbar G) z‖ ≤ _
  rw [← dbar_direction hg v,mul_comm]
  have he := norm_iteratedFDeriv_clm_apply_const (n:=1) (c:=v) (hg.fderiv_right (m:=1) (by norm_num)) le_rfl
  rw [norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one] at he
  exact (norm_dbar _ _).trans he

lemma FrozenAt.defect [CompleteSpace Y] {q : ℂ → Point n Y} {z : ℂ} (h : L.FrozenAt bg i F S 2 r C (q z))
    (hq : AnalyticAt ℂ (lowerPoint i ∘ q) z) (hb : ∀ᶠ t in 𝓝 z,L.Balanced bg (q t)) (hH : 1 ≤ H)
    (hs : ∀ k ≤ 2,‖iteratedFDeriv ℝ k (lowerPoint i ∘ q) z‖ ≤ H) :
    jetNorm (dbar (F ∘ q)) z ≤ (H + 2*H^2)*jetSize 2 (S.live-S.frozen (q z)) (lowerPoint i (q z)) := by
  let g := S.frozen (q z) ∘ lowerPoint i ∘ q
  have ha : AnalyticAt ℂ g z := h.hol.comp_of_eq hq rfl
  have hd : ContDiffAt ℝ 2 (lowerPoint i ∘ q) z := hq.restrictScalars.contDiffAt
  have hh : ContDiffAt ℝ 2 (F ∘ q-g) z := (h.regular hd hb).sub ha.restrictScalars.contDiffAt
  have he := dbar_jet_add hh ha.restrictScalars.contDiffAt
  simp only [Pi.sub_apply,sub_add_cancel,dbar_jet_zero ha,add_zero] at he
  have h₁ := h.response_jet hd hb hH hs one_le_two
  have h₂ := h.response_jet hd hb hH hs le_rfl
  exact (he.trans (dbar_size hh)).trans ((add_le_add h₁ h₂).trans_eq (by norm_num;ring))

end Hilbert16.Flags.Layout


