module

public import Hilbert16.Elimination.Detection
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
# Testing one more ordinary derivative

A uniform lower bound for the magnitude of a derivative on a
fixed short line segment contradicts convergence to zero at
both endpoints. This avoids assuming a uniform complex radius.
-/

noncomputable section
open Filter Function Set Topology
namespace Hilbert16.Elimination.Box
variable {B : Box} {F G : B.Scalar}

def Along (F G : B.Scalar) (v : B.Y) : Prop :=
  ∀ᶠ q in B.ranges, HasDerivAt (fun t : ℝ => F (q.1,q.2 + t • v)) (G q) 0

theorem shift_deriv {x : B.X} {v y : B.Y} {s : ℝ}
    (h : HasDerivAt (fun t : ℝ => F (x,y + s • v + t • v)) (G (x,y + s • v)) 0) :
    HasDerivAt (fun t : ℝ => F (x,y + t • v)) (G (x,y + s • v)) s := by
  rw [← sub_self s] at h
  have hd := h.comp (h := fun t => t - s) s ((hasDerivAt_id s).sub_const s)
  have he (t : ℝ) : y + s • v + (t-s) • v = y + t • v := by
    rw [add_assoc,← add_smul,add_sub_cancel]
  simpa only [comp_def,id_eq,mul_one,he] using hd

theorem Along.not_away {v : B.Y} (h : Along F G v) (hf : B.VanishesAtTargets F) :
    ¬ B.Away G := by
  intro hG
  have hh := (ordinary_near h).and (eventually_eventually_nhds.mpr hf)
  obtain ⟨y,⟨c,hc,he⟩,ha,hf⟩ := (hG.and_eventually hh).exists
  obtain ⟨U,hU,V,hV,he⟩ := mem_prod_iff.mp (ha.and he)
  let p := fun t : ℝ => y + t • v
  have hp : Tendsto p (𝓝 0) (𝓝 y) := by
    have hp : Continuous p := by unfold p; fun_prop
    simpa [p] using hp.tendsto 0
  have hnear := hp.eventually ((show ∀ᶠ z in 𝓝 y, z ∈ V from hV).and hf)
  obtain ⟨a,b,hb,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnear
  let d := b/2
  have hd : 0 < d := half_pos hb.2
  have hq (t : ℝ) (ht : t ∈ Icc 0 d) :
      p t ∈ V ∧ Tendsto (fun i => F (B.x i,p t)) atTop (𝓝 0) :=
    hi ⟨hb.1.trans_le ht.1,ht.2.trans_lt (half_lt_self hb.2)⟩
  let u := fun i t => F (B.x i,p t)
  have hm : ∀ᶠ i in atTop, c ≤ |(u i d - u i 0)/(d-0)| := by
    filter_upwards [B.hx.eventually hU] with i hi
    have hh (t : ℝ) (ht : t ∈ Icc 0 d) :
        HasDerivAt (u i) (G (B.x i,p t)) t ∧ c ≤ |G (B.x i,p t)| := by
      have hh := he (show (B.x i,p t) ∈ U ×ˢ V from ⟨hi,(hq t ht).1⟩)
      exact ⟨shift_deriv hh.1,hh.2⟩
    obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (u i) (fun t => G (B.x i,p t)) hd
      (fun t ht => (hh _ ht).1.continuousAt.continuousWithinAt)
      (fun t ht => (hh _ (Ioo_subset_Icc_self ht)).1)
    rw [← he]
    exact (hh _ (Ioo_subset_Icc_self ht)).2
  have h₁ := (hq d ⟨hd.le,le_rfl⟩).2
  have h₂ := (hq 0 ⟨le_rfl,hd.le⟩).2
  have hn := ge_of_tendsto (((h₁.sub h₂).div_const (d-0)).abs) hm
  simp only [sub_self,zero_div,abs_zero] at hn
  exact hc.not_ge hn

theorem Along.small {v : B.Y} (h : Along F G v) (hf : B.Small F) (hg : B.Resolved G) : B.Small G :=
  hg.alternative.resolve_right (h.not_away hf.targets)

end Hilbert16.Elimination.Box
