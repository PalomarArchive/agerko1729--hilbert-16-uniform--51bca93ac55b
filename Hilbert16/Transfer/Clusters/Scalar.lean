module

public import Hilbert16.Transfer.Clusters.Taylor

@[expose] public section

/-! The analytic scalar equation as a family of angular transfers. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {L : Letters I} {J : Set Y}
open Metric Letters
variable [Fintype I] {Q : Set I} {p : Y} {f : Y × (I → ℂ) → ℂ}

namespace Input

variable (H : Input L Q p f) {y : Y}

lemma fit (hy : H.Good y) : H.budget.Fits (H.terms y) := by
  intro w
  have ht := H.T.majorant y hy.mem w.val
  have hv := factors_active (H.g y) L H.T.span_pos.le H.rpos.le hy.amp hy.fast w
  have hp := H.mpos
  have hr := H.rpos
  rw [terms,norm_mul,norm_mul]
  calc
    _ = (‖H.D‖*H.M*‖H.T.coeff w.val y‖) * (‖(w.val.map (H.g y)).prod‖*Real.exp (2*(w.val.map L.degree).sum)) := by
      unfold Letters.lift; ring
    _ ≤ (‖H.D‖*H.M*‖H.T.coeff w.val y‖)*(H.rate*H.T.span^w.val.length) := by gcongr
    _ = (H.rate*‖H.D‖*H.M)*(‖H.T.coeff w.val y‖*H.T.span^w.val.length) := by ring
    _ ≤ (H.rate*‖H.D‖*H.M)*H.T.bound w.val := by gcongr
    _ = _ := by unfold budget cost; ring

lemma analytic (hy : H.Good y) (w : Active Q) : AnalyticAt ℂ (fun y => H.terms y w) y := by
  have hi (s : List I) : AnalyticAt ℂ (fun y => (s.map (H.g y)).prod) y := by
    induction s with
    | nil => exact analyticAt_const
    | cons i w ih => exact (hy.hg i).mul ih
  exact (analyticAt_const.mul (H.T.analytic w _ hy.mem)).mul (hi _)

def family : Family (L.lift Q) H.domain where
  A := H.A
  M := H.M
  B := H.budget
  g := H.terms
  u := H.u
  openJ := isOpen_interior
  hg := fun w _ hy => H.analytic (interior_subset hy) w
  hu := fun _ hy => (interior_subset hy).hu
  fits := fun _ hy => H.fit (interior_subset hy)
  small := fun _ hy => (interior_subset hy).small

lemma admits {R : Rates H.A} (h : L.Generators R.S) (hp : L.Fast Q (height 0) (2*H.A)) :
    H.family.Admits R := ⟨h.raise _ _,hp.raise _ _⟩

def state (x : (ℂ × ℂ) × Y) (t u : ℂ) := L.profiles (H.g x.2) x.1.1 x.1.2 t u

theorem field {t u : ℂ} (hy : H.Good y) (hv : ‖H.state ((c,z),y) t u‖ ≤ H.T.span) :
    (H.family.mode ((c,z),y)).field t u = H.D * (f (y,H.state ((c,z),y) t u) - f (y,erase Q (H.state ((c,z),y) t u))) := by
  let v := H.state ((c,z),y) t u
  have he : ‖erase Q v‖ ≤ H.T.span := by
    rw [pi_norm_le_iff_of_nonneg H.T.span_pos.le]
    intro i
    unfold erase
    split_ifs
    · simpa using H.T.span_pos.le
    exact (norm_le_pi_norm v i).trans hv
  have ht := (active_sum Q (H.T.sums _ hy.mem _ hv) (H.T.sums _ hy.mem _ he)).mul_left H.D
  refine (tsum_congr (fun w : Active Q => ?_)).trans ht.tsum_eq
  change H.terms y w * Complex.exp (-value (w.val.map L.left).sum c*t) *
    Complex.exp (-value (w.val.map L.right).sum c*(z-t)) * u^(w.val.map L.degree).sum =
      H.D * (H.T.coeff w.val y * (w.val.map (L.profiles (H.g y) c z t u)).prod)
  rw [product,terms]
  ring

lemma real_bound (hy : H.Good y) {c z t : ℝ} (hp : L.Fast Q (height c) H.A)
    (ht : t ∈ Icc 0 z) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    ‖H.state ((c,z),y) t u‖ ≤ H.T.span := by
  have ha {a : Charge} {s : ℝ} (hs : 0 ≤ s) (he : 0 ≤ height c a) :
      ‖Complex.exp (-value a c*s)‖ ≤ 1 := by
    rw [exp_total,Real.exp_le_one_iff,neg_nonpos]
    exact (mul_nonneg hs (norm_nonneg _)).trans (real_sector _ _ hs he)
  rw [pi_norm_le_iff_of_nonneg H.T.span_pos.le]
  intro i
  simp only [state,profiles,Mode.letter,norm_mul,norm_pow,← Complex.ofReal_sub]
  refine (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hu)).trans ?_
  refine (mul_le_of_le_one_right (by positivity) (ha (sub_nonneg.mpr ht.2) (hp.right _))).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) (ha ht.1 (hp.left _))).trans ?_
  exact (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp_iff.mpr (by positivity))).trans (hy.amp i)

theorem normalized {c z : ℝ} (hy : H.Good y) (hp : L.Fast Q (height c) H.A) (hz : 0 < z)
    {v : ℝ → ℂ} (h₀ : v 0 = H.u y) (hb : ∀ t : Time, ‖v t‖ ≤ 1)
    (hd : ∀ t : Time, let X := H.state ((c,z),y) (z*(t:ℝ)) (v t)
      HasDerivAt v (z*(H.D*(f (y,X)-f (y,erase Q X))-value L.damp c*v t)) (t:ℝ)) :
    H.family.endpt ((c,z),y) = v 1 := by
  unfold Family.endpt
  change (H.family.mode ((c,z),y)).endpt (H.u y) = _
  rw [← h₀]
  refine Mode.normalized _ (H.fit hy) (hp.raise _ _) rfl rfl hz hb (fun t => ?_)
  have ht := H.real_bound hy hp (show z*(t:ℝ) ∈ Icc 0 z from
    ⟨mul_nonneg hz.le t.2.1,mul_le_of_le_one_right hz.le t.2.2⟩) (hb t)
  rw [Complex.ofReal_mul] at ht
  rw [H.field hy ht]
  exact hd t

end Input
end Hilbert16.Transfer.Cluster

