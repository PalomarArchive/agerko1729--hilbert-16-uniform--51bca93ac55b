module

public import Hilbert16.Flags.Freezing.Jet
public import Hilbert16.Flags.Freezing.Budget

@[expose] public section

/-! Holomorphic composition of frozen jets at a single point. -/

noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β ι Y : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n N : ℕ}
  {L : Layout f l n} {i : Fin (n+1)} {z : Point n Y} {r C t K : ℝ}

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {bg : Fin (n+1) → Y → ℂ} {J : Set Y} {F : Point n Y → ℂ} {S : RowFormula n Y}


lemma FrozenAt.frozen_size (h : L.FrozenAt bg i F S N r C z) (hm : L.Compensation i z t K)
    (hr : 0 ≤ r) (hc : 0 ≤ C) :
    jetSize N (S.frozen z) (lowerPoint i z) ≤ 2*Real.exp (C*(1+(z.1 i).re)) := by
  have hx : 1 ≤ Real.exp (C*(1+(z.1 i).re)) := Real.one_le_exp_iff.mpr (mul_nonneg hc (by linarith [hm.nonneg]))
  have hs : ContDiffAt ℝ N (S.live-S.frozen z) (lowerPoint i z) :=
    h.smooth.sub h.hol.restrictScalars.contDiffAt
  have ht := jetSize.sub h.smooth hs
  rw [sub_sub_cancel] at ht
  linarith [hm.unit h.error hr,h.growth]

def RowFormula.apply (S : ι → RowFormula n Y) (g : (ι → ℂ) → ℂ) : RowFormula n Y where
  live w := g (fun j => (S j).live w)
  frozen z w := g (fun j => (S j).frozen z w)

variable {T : ι → RowFormula n Y} {G : ι → Point n Y → ℂ} {g : (ι → ℂ) → ℂ}
  {W : ℝ}

omit [Fintype ι] [NormedSpace ℂ Y] [NormedSpace ℝ Y] in
lemma RowFormula.Stationary.apply (ht : ∀ j,(T j).Stationary) (g : (ι → ℂ) → ℂ) :
    (RowFormula.apply T g).Stationary := by
  intro z y
  funext w
  exact congrArg g (funext fun j => congrFun (ht j z y) w)

def jetSize.opCost (N : ℕ) (C W : ℝ) := |jetSize.factor N|+W+N*(2+C)

theorem FrozenAt.operation (h : ∀ j,L.FrozenAt bg i (G j) (T j) N r C z) (hr : 0 ≤ r) (hc : 0 ≤ C)
    (hm : L.Compensation i z (r/2) (jetSize.opCost N C W))
    (hg : AnalyticAt ℂ g (fun j => (T j).live (lowerPoint i z)))
    (hG : ∀ k ≤ N,‖iteratedFDeriv ℝ k g (fun j => (T j).live (lowerPoint i z))‖ ≤ Real.exp (W*(1+(z.1 i).re))) :
    L.FrozenAt bg i (fun w => g (fun j => G j w)) (RowFormula.apply T g) N (r/2) (jetSize.opCost N C W) z := by
  let x := lowerPoint i z
  let a := fun w j => (T j).live w
  let b := fun w j => (T j).frozen z w
  let A := 2*Real.exp (C*(1+(z.1 i).re))
  have hu : 1 ≤ 1+(z.1 i).re := by linarith [hm.nonneg]
  have hA : 1 ≤ A := by
    unfold A
    linarith [Real.one_le_exp_iff.mpr (mul_nonneg hc (zero_le_one.trans hu))]
  have ha : ContDiffAt ℝ N a x := contDiffAt_pi.mpr (fun j => (h j).smooth)
  have hb : AnalyticAt ℂ b x := analyticAt_pi_iff.mpr (fun j => (h j).hol)
  have he : a x = b x := funext fun j => (h j).agrees
  have hb' : ∀ j,ContDiffAt ℝ N ((T j).frozen z) x := fun j => (h j).hol.restrictScalars.contDiffAt
  have hd' : ∀ j,ContDiffAt ℝ N ((T j).live-(T j).frozen z) x := fun j => (h j).smooth.sub (hb' j)
  obtain ⟨D,hD,hd,hdm⟩ := JetDamped.majorant L i z r
  have h₁ (k) (hk : k ≤ N) : ‖iteratedFDeriv ℝ k a x‖ ≤ A :=
    jetSize.vector _ (fun j => (h j).smooth) hk (zero_le_one.trans hA) fun j =>
      ((jetSize.single _ _ hk).trans (h j).growth).trans (le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num))
  have h₂ (k) (hk : k ≤ N) : ‖iteratedFDeriv ℝ k b x‖ ≤ A :=
    jetSize.vector _ hb' hk (zero_le_one.trans hA) fun j =>
      (jetSize.single _ _ hk).trans ((h j).frozen_size hm hr hc)
  have h₃ (k) (hk : k ≤ N) : ‖iteratedFDeriv ℝ k (a-b) x‖ ≤ D :=
    jetSize.vector _ hd' hk hD fun j => (jetSize.single _ _ hk).trans (hdm _ (h j).error)
  have hk := jet_pow_cost hu (jetSize.factor N) C W N
  have hg' : ContDiffAt ℝ N g (a x) := hg.restrictScalars.contDiffAt
  have hh := jetSize.composition ha hb.restrictScalars.contDiffAt he hg' hA hD h₁ h₂ hG h₃
  refine ⟨?_,hg'.comp x ha,hg.comp_of_eq hb he.symm,congrArg g he,hh.1.trans hk,
    hm.absorb hd (jetSize.nonneg _ _ _) (hh.2.trans (mul_le_mul_of_nonneg_right hk hD))⟩
  filter_upwards [eventually_all.mpr (fun j => (h j).reads)] with w hw v hv he
  exact congrArg g (funext fun j => hw j v hv he)

lemma FrozenAt.priced_op {a : ℂ}
    (h : ∀ j,L.FrozenAt bg i (G j) (T j) N r (jetPrice i z a C) z) (hr : 0 ≤ r) (hc : 0 ≤ C)
    (hm : L.Compensation i z (r/2) (jetPrice i z a (jetSize.opCost N C W)))
    (hg : AnalyticAt ℂ g (fun j => (T j).live (lowerPoint i z)))
    (hG : ∀ k ≤ N,‖iteratedFDeriv ℝ k g (fun j => (T j).live (lowerPoint i z))‖ ≤
      Real.exp (W*(1+(z.1 i).re+costHeight i a))) :
    L.FrozenAt bg i (fun w => g (fun j => G j w)) (RowFormula.apply T g) N (r/2)
      (jetPrice i z a (jetSize.opCost N C W)) z := by
  have hh : jetSize.opCost N (jetPrice i z a C) (jetPrice i z a W) ≤ jetPrice i z a (jetSize.opCost N C W) := by
    have hv := jetPrice_grows (x := a) hm.nonneg (show 0 ≤ |jetSize.factor N|+N*2 by positivity)
    simp only [jetPrice,jetSize.opCost] at hv ⊢
    linarith only [hv]
  have ha := hc.trans (jetPrice_grows (x := a) hm.nonneg hc)
  rw [← jetPrice_mul hm.nonneg W] at hG
  exact (FrozenAt.operation h hr ha (hm.smaller hh) hg hG).weaken hm le_rfl hh

end Hilbert16.Flags.Layout
