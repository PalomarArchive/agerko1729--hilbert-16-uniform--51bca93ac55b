module

public import Hilbert16.Flags.Freezing.Apply
public import Hilbert16.Transfer.Gevrey.Cauchy

@[expose] public section

/-! Polynomial operations need only a growth bound on their inputs. -/

noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β ι Y : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n N : ℕ}
  {L : Layout f l n} {i : Fin (n+1)} {z : Point n Y} {r C t K M : ℝ}

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {bg : Fin (n+1) → Y → ℂ} {J : Set Y} {F : Point n Y → ℂ} {S : RowFormula n Y}

variable {G : ι → Point n Y → ℂ} {g : (ι → ℂ) → ℂ} {q : ℕ}

omit [NormedSpace ℝ Y] in
lemma FreezingOp.polynomial (hg : ∀ x,AnalyticAt ℂ g x)
    (hh : ∀ R ≥ (1:ℝ), ∀ x,(∀ j,‖x j‖ ≤ R) → ‖g x‖ ≤ K*R^q) : L.FreezingOp M bg J i G g := by
  refine fun _ _ β m _ B U p T ord V _ => .of_forall fun e N C hc => ?_
  let P := (1+((N:ℝ)+1)/1)^N
  refine ⟨|K*P|+0+q*(2+C),?_⟩
  filter_upwards [((T.re_large i 0).eventually_ge_atTop 0).filter_mono (T.active_zone i e 0)] with x hx h
  let a := fun j => G j (T.point ord x)
  let u := 1+T.re i x+costHeight i x.2
  have hu : 1 ≤ u := by unfold u; linarith [costHeight_nonneg i x.2]
  let R := Real.exp (C*u)
  have hR : 1 ≤ R := Real.one_le_exp_iff.mpr (mul_nonneg hc (zero_le_one.trans hu))
  have hv : AnalyticSeries.Bound g a 1 (K*(2*R)^q) := by
    refine ⟨fun y _ => hg y,fun y hy => hh _ (by linarith) y fun j => ?_⟩
    have hj := (dist_le_pi_dist y a j).trans (Metric.mem_closedBall.mp hy)
    rw [dist_eq_norm] at hj
    have hj' : ‖a j‖ ≤ R := h j
    linarith [norm_sub_norm_le (y j) (a j)]
  refine ⟨hg _,fun k hk => (hv.uniform_jet one_pos hk).trans ?_⟩
  have hp := jet_pow_cost hu (K*P) C 0 q
  rw [zero_mul,Real.exp_zero,mul_one] at hp
  refine le_trans ?_ hp
  exact le_of_eq (by dsimp [P,R]; ring)

variable {k : ℕ}

lemma FreezingSince.univ_sum (h : ∀ j,L.FreezingSince k M bg J i (G j)) : L.FreezingSince k M bg J i (∑ j,G j) := by
  let g : (ι → ℂ) → ℂ := fun u => ∑ j,u j
  have hg : L.FreezingOp M bg J i G g := by
    refine FreezingOp.polynomial (q := 1) (K := Fintype.card ι) ?_ ?_
    · intro x
      exact Finset.analyticAt_fun_sum _ fun j _ => (ContinuousLinearMap.proj j : (ι → ℂ) →L[ℂ] ℂ).analyticAt x
    intro R _ x hx
    refine (norm_sum_le _ _).trans ?_
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hx j)
  rw [show (∑ j,G j) = (fun w => g (fun j => G j w)) from funext (fun _ => Finset.sum_apply _ _ _)]
  exact FreezingSince.apply h (hg.since k)

lemma FreezingSince.sum {I : Type} (s : Finset I) {G : I → Point n Y → ℂ}
    (h : ∀ j ∈ s,L.FreezingSince k M bg J i (G j)) : L.FreezingSince k M bg J i (∑ j ∈ s,G j) := by
  rw [← Finset.sum_attach]
  exact FreezingSince.univ_sum (fun j : s => h j j.property)

lemma FreezingSince.zero : L.FreezingSince k M bg J i 0 := by
  have hh := FreezingSince.sum (L := L) (M := M) (k := k) (bg := bg) (J := J) (i := i) ∅ (G := fun _ : Unit => 0)
    (fun _ h => (Finset.notMem_empty _ h).elim)
  simpa using hh

lemma FreezingSince.mul {G : Point n Y → ℂ} (hf : L.FreezingSince k M bg J i F) (hg : L.FreezingSince k M bg J i G) :
    L.FreezingSince k M bg J i (F*G) := by
  let H : Bool → Point n Y → ℂ := fun b => if b then F else G
  let g : (Bool → ℂ) → ℂ := fun u => u true * u false
  have hh : ∀ b,L.FreezingSince k M bg J i (H b) := by intro b;cases b <;> assumption
  have hk : L.FreezingOp M bg J i H g := by
    refine FreezingOp.polynomial (q := 2) (K := 1) ?_ ?_
    · intro x
      exact ((ContinuousLinearMap.proj true : (Bool → ℂ) →L[ℂ] ℂ).analyticAt x).mul
        ((ContinuousLinearMap.proj false : (Bool → ℂ) →L[ℂ] ℂ).analyticAt x)
    intro R hR x hx
    unfold g
    rw [norm_mul,one_mul,pow_two]
    exact mul_le_mul (hx _) (hx _) (norm_nonneg _) (zero_le_one.trans hR)
  exact FreezingSince.apply hh (hk.since k)

lemma FreezingOn.univ_sum (h : ∀ j,L.FreezingOn M bg J i (G j)) : L.FreezingOn M bg J i (∑ j,G j) :=
  FreezingSince.univ_sum (k := 0) h

lemma FreezingOn.sum {I : Type} (s : Finset I) {G : I → Point n Y → ℂ}
    (h : ∀ j ∈ s,L.FreezingOn M bg J i (G j)) : L.FreezingOn M bg J i (∑ j ∈ s,G j) :=
  FreezingSince.sum (k := 0) s h

lemma FreezingOn.zero : L.FreezingOn M bg J i 0 :=
  FreezingSince.zero (k := 0)

lemma FreezingOn.mul {G : Point n Y → ℂ} (hf : L.FreezingOn M bg J i F) (hg : L.FreezingOn M bg J i G) :
    L.FreezingOn M bg J i (F*G) :=
  FreezingSince.mul (k := 0) hf hg

end Hilbert16.Flags.Layout
