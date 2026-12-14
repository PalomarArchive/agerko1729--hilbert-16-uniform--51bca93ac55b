module

public import Hilbert16.Transfer.Matched.Track

@[expose] public section

/-! Simultaneous convergence of all ordinary arguments on the radial path. -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour
variable {q₀ : Option ℂ} {ξ : ℂ} {e : Bool} {b C s : ℝ}
open Transfer.Sector.Root (Scene)

namespace Anchor
variable (h : Anchor e b q₀)
include h

lemma lower (hs : 0<s) :
    Tendsto (fun t => Scene.ratio s (q (ray q₀ ξ t)) (Q (ray q₀ ξ t))) atTop (𝓝 0) := by
  have hh := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hs))).ofReal
  rw [Complex.ofReal_zero] at hh
  exact hh.congr' ((h.readings (s:=s) (ξ:=ξ)).mono fun _ hi => hi.2.2.symm)

lemma upper (ht : ∀ᶠ t in atTop,Admissible e C (ray q₀ ξ t)) :
    Tendsto (fun t => Scene.ratio s (home (ray q₀ ξ t) true) (Q (ray q₀ ξ t))) atTop (𝓝 1) := by
  have hh := ((h.offset_zero (ξ:=ξ)).const_mul (s:ℂ)).cexp
  rw [mul_zero,Complex.exp_zero] at hh
  refine hh.congr' (ht.mono fun t ht => ?_)
  dsimp only
  rw [ratio_diff]
  have hd := ht.end_node.logarithm (add_nonneg ht.start.le ht.length_pos.le)
  change Complex.log (home _ true) = _ at hd
  rw [diff,hd,add_sub_cancel_left]; rfl

lemma log_zero (hs : 0 < s) (ht : ∀ᶠ t in atTop,Admissible e C (ray q₀ ξ t)) :
    Tendsto (fun t => let v:=ray q₀ ξ t; Scene.ratio s (q v) (Q v)*diff (q v) (home v true)) atTop (𝓝 0) := by
  have hh := (recoil hs).ofReal.add ((h.lower (ξ:=ξ) hs).mul (h.offset_zero (ξ:=ξ)))
  simp only [Complex.ofReal_zero,mul_zero,add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [ht,h.readings (s:=s) (ξ:=ξ)] with t ht hv
  let v := ray q₀ ξ t
  have hd := ht.end_node.logarithm (add_nonneg ht.start.le ht.length_pos.le)
  have ha : diff (q v) (home v true)=(t:ℂ)+offset (q v) ξ (Q v) := by
    rw [← hv.1]
    change Complex.log (home v true)=Complex.log (Q v)+offset (q v) ξ (Q v) at hd
    unfold diff; rw [hd]; ring
  change (↑(Real.exp (-s*t)*t):ℂ)+Scene.ratio s (q v) (Q v)*offset (q v) ξ (Q v)=Scene.ratio s (q v) (Q v)*diff (q v) (home v true)
  rw [ha,mul_add,Complex.ofReal_mul,← hv.2.2]

theorem focus {d : ℝ} (hb : 8*max 1 d ≤ b) (hs : 0<s) (ht : ∀ᶠ t in atTop,Admissible e C (ray q₀ ξ t)) :
    Focus atTop (ray q₀ ξ) (fun _ => e) e q₀ d s := by
  refine ⟨?_,?_,h.lower hs,h.upper ht,h.log_zero hs ht⟩
  · rintro rfl
    simpa [q_ray,Complex.norm_real,abs_of_pos,Real.exp_pos,-Complex.ofReal_exp] using Real.tendsto_exp_atTop
  rintro w rfl
  obtain ⟨t,ht⟩ := ht.exists
  exact ⟨(ht.home_range false (hb.trans_lt (h w rfl).1)).1,ht.inner,tendsto_const_nhds,.of_forall fun _ => rfl⟩

end Anchor
end Hilbert16.Interior.Contour

