module

public import Hilbert16.Transfer.Clusters.Site
public import Mathlib.Analysis.Calculus.SmoothSeries

@[expose] public section

/-! The adjoint series is constant along classical trajectories.
At terminal time only the empty word remains. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}
namespace Mode
variable {L : Letters I} (S : Mode L)
variable {A M : ℝ} {t u : ℂ}

variable {B : L.Budget A M} {z c : ℝ} {f : ℝ → ℂ}

theorem endpoint_eq (hg : B.Fits S.g) (hp : L.Positive (height c) A) (hz : S.z = z) (hc : S.c = c)
    (hpos : 0 ≤ z) (hb : ∀ t ∈ Icc 0 z, ‖f t‖ ≤ 1) (hf : ContinuousOn f (Icc 0 z))
    (hd : ∀ t ∈ Ioo 0 z, HasDerivAt f (S.field t (f t)-value L.damp S.c*f t) t) :
    S.endpt (f 0) = f z := by
  let g := fun w (t : ℝ) => S.read w t (f t)
  let v := fun w (t : ℝ) => S.deriv w t (f t)*S.field t (f t)-S.loss w t (f t)
  have hs (t) (ht : t ∈ Icc 0 z) : S.Site A t (f t) := Site.real hc hz B.pos hp ht (hb _ ht)
  have hu (w) : ContinuousOn (g w) (Icc 0 z) := by
    have he : Continuous (S.gain w) := continuous_iff_continuousAt.mpr fun u => (S.gain_deriv w u).continuousAt
    exact (he.comp Complex.continuous_ofReal).continuousOn.mul (hf.pow _)
  have hi : ContinuousOn (fun t => ∑' w, g w t) (Icc 0 z) :=
    continuousOn_tsum hu B.summable fun w t ht => (hs _ ht).read_bound hg w
  have hk (t) (ht : t ∈ Ioo 0 z) : HasDerivAt (fun t => ∑' w, g w t) 0 t := by
    have h' := hs t (Ioo_subset_Icc_self ht)
    have ha : HasDerivAt (fun t => ∑' w, g w t) (∑' w, v w t) t := by
      refine hasDerivAt_tsum_of_isPreconnected (B.summable.add B.summable) isOpen_Ioo isPreconnected_Ioo
        (fun w s hs => S.read_deriv (hd s hs) w) ?_ ht (B.summable.of_norm_bounded (h'.read_bound hg)) ht
      intro w s he
      have hl := hs s (Ioo_subset_Icc_self he)
      exact (norm_sub_le _ _).trans (add_le_add (hl.product hg w) (hl.loss_bound hg w))
    exact ha.congr_deriv (h'.zero hg)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpos hi hk intervalIntegrable_const
  rw [intervalIntegral.integral_zero,eq_comm,sub_eq_zero] at he
  have hh : ∑' w, g w z = f z := by
    simp [g,← hz,terminal]
  simpa [endpt,g] using he.symm.trans hh

theorem normalized (hg : B.Fits S.g) (hp : L.Positive (height c) A) (hz : S.z = z) (hc : S.c = c)
    (hpos : 0 < z) (hb : ∀ t : Time, ‖f t‖ ≤ 1)
    (hd : ∀ t : Time, HasDerivAt f (z*(S.field (z*(t:ℝ)) (f t)-value L.damp S.c*f t)) (t:ℝ)) :
    S.endpt (f 0) = f 1 := by
  let u (t : ℝ) (ht : t ∈ Icc 0 z) : Time := ⟨t/z,div_nonneg ht.1 hpos.le,(div_le_one hpos).mpr ht.2⟩
  have he (t) (ht : t ∈ Icc 0 z) :
      HasDerivAt (fun t => f (t/z)) (S.field t (f (t/z))-value L.damp S.c*f (t/z)) t := by
    have hi := (hd (u t ht)).scomp_of_eq t ((hasDerivAt_id' t).div_const z) rfl
    refine hi.congr_deriv ?_
    have hn := Complex.ofReal_ne_zero.mpr hpos.ne'
    simp only [u,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_inv,mul_div_cancel₀ _ hn,one_div,inv_mul_cancel_left₀ hn]
  have hi := S.endpoint_eq hg hp hz hc hpos.le (fun t ht => hb (u t ht))
    (fun t ht => (he t ht).continuousAt.continuousWithinAt) (fun t ht => he t (Ioo_subset_Icc_self ht))
  simpa [hpos.ne'] using hi

end Mode
end Hilbert16.Transfer.Cluster

