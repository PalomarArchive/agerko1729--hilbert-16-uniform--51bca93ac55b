module

public import Hilbert16.Flags.Drifting.Formula
public import Hilbert16.Flags.Drifting.Jets

@[expose] public section

/-! Propagation of smooth background defects through the path
recursion. A chain of exponentials costs at most one angular rate. -/

noncomputable section
open Filter Function Set Complex Topology Asymptotics
open scoped Classical
namespace Hilbert16.Flags.Layout
open CauchyGreen
variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {i j k : Fin (n+1)} {w : β → ℝ}

namespace Ray
variable (R : L.Ray m)

def site (p : β × ℝ) := point (R.height p.1) p.2
def logPath (j : Fin (n+1)) (p : β × ℝ) := L.path (R.anchor p.1) (R.test p.1) j
def defect (j : Fin (n+1)) (p : β × ℝ) := dbar (R.logPath j p) (R.site p)

structure SmoothSlab (w : β → ℝ) (i : Fin (n+1)) : Prop where
  smooth : R.Smooth
  width : Width m w (R.D i)
  controlled : R.Controlled w i
  test : ∀ᶠ p in slab m w, ∀ j ≤ i,L.dep j → ContDiffAt ℝ 2 (R.test p.1 j) (R.site p)

variable {R} [l.NeBot]
private lemma Smooth.chain (h : R.Smooth)
    (hi : L.dep i) (hj : L.coeff i j ≠ 0) : R.W j =O[m] R.D i := by
  have hv := (controls_of_remainder (L.coeff_pos hi) (h.rates _).W_grows
    (h.dep_remainder hi (fun j _ => h.rates j))).2
  rcases (L.coeff_le_child hj).eq_or_lt with rfl|hj
  · exact hv
  exact ((h.rates _).W_small (h.rates _) hj).isBigO.trans hv


namespace SmoothSlab
variable (h : R.SmoothSlab w i)
include h

lemma mono (hj : j ≤ i) : R.SmoothSlab w j :=
  ⟨h.smooth,h.width.mono (h.smooth.D_bigO hj),h.controlled.mono hj,
    h.test.mono fun _ ht k hk => ht k (hk.trans hj)⟩

lemma regular : ∀ᶠ p in slab m w, ∀ j ≤ i, ContDiffAt ℝ 2 (R.logPath j p) (R.site p) := by
  filter_upwards [h.test,h.smooth.no_poles h.width h.controlled] with p ht hc
  exact L.path_smooth ht hc

lemma free (hi : ¬ L.dep i) : ∀ᶠ p in slab m w, AnalyticAt ℂ (R.logPath i p) (R.site p) :=
  (h.smooth.no_poles h.width h.controlled).mono fun _ hc => L.free_analytic hc hi

lemma amplitude : (fun p => exp (R.logPath i p (R.site p))) =O[slab m w] (R.Z i ∘ Prod.fst) :=
  (h.smooth.angular _ h.width h.controlled).value.exp_order h.width

lemma one_rate : (fun _ => (1:ℝ)) =O[slab m w] (R.D i ∘ Prod.fst) :=
  ((isLittleO_const_id_atTop (1:ℝ)).comp_tendsto ((h.smooth.D_grows i).comp slab_fst)).isBigO

lemma propagate {δ : β × ℝ → ℝ}
    (hb : ∀ j ≤ i, L.dep j → (fun p => dbar (R.test p.1 j) (R.site p)) =O[slab m w] δ)
    (hj : j ≤ i) : R.defect j =O[slab m w] ((R.D j ∘ Prod.fst)*δ) := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    by_cases hd : L.dep j
    · have hu (k) (hk : k ∈ L.sources j) :
          (fun p => (L.coeff j k:ℂ)*exp (R.logPath k p (R.site p))*R.defect k p)
            =O[slab m w] ((R.D j ∘ Prod.fst)*δ) := by
        have hl := L.source_lt hd hk
        have he := hl.le.trans hj
        have hv := ((h.mono he).amplitude.const_mul_left (L.coeff j k:ℂ)).mul (ih k hl he)
        have ht := (h.smooth.chain hd (Finset.mem_filter.mp hk).2).comp_tendsto (slab_fst (w := w))
        refine hv.trans ?_
        exact (ht.mul (isBigO_refl δ _)).congr_left fun _ => mul_assoc _ _ _
      have hv : δ =O[slab m w] ((R.D j ∘ Prod.fst)*δ) :=
        ((h.mono hj).one_rate.mul (isBigO_refl δ _)).congr_left fun _ => one_mul _
      refine ((IsBigO.sum hu).add ((hb j hj hd).trans hv)).congr' ?_ .rfl
      filter_upwards [h.regular,h.test] with p hp ht
      rw [Finset.sum_apply]
      exact (L.path_dbar_sum hd ((ht j hj hd).differentiableAt (by norm_num))
        (fun k hk => (hp k (hk.le.trans hj)).differentiableAt (by norm_num))).symm
    refine (isBigO_zero _ _).congr' ?_ .rfl
    exact ((h.mono hj).free hd).mono fun _ hp => (dbar_eq_zero hp.differentiableAt).symm

end SmoothSlab
end Ray

variable {B W Y C : ℝ}
theorem driftSmoothSlab [l.NeBot] (L : Layout f l n) (hC : C ≤ W) (i : Fin (n+1)) :
    let R := L.driftRay B W Y
    R.SmoothSlab (R.strip i C) i := by
  have hs := L.drift_smooth B W Y
  have hc := L.drift_cover (B := B) (Y := Y) hC i
  exact ⟨hs,hs.width C i,hc.controlled i,hc.mono fun p hp j _ hj => p.1.2.1.2.smooth _ hp j hj⟩

end Hilbert16.Flags.Layout
