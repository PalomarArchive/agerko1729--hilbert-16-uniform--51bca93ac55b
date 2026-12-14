module

public import Hilbert16.Transfer.Rapid.Origin

@[expose] public section

/-! Limit at the zero charge. Passing from transverse to positive
real slopes uses continuity of both sides, with a uniform bound. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}
open scoped Classical
namespace Rapid
variable {L : Letters I} {ω : ℝ} {j i m n : ℕ}
open Residue
variable {δ B : ℝ} {N : ℕ} {u : Charge}
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {J : Set Y} {F : Family L J} {y : Y} {C d A T : ℝ} {w : List I}
namespace Scheme
variable (P : Scheme F ω)
include P

def lead (_P : Scheme F ω) (c : ℂ) (y : Y) := F.pole (label ω 0 0,0) (c,y)
def errorBound (_P : Scheme F ω) (c z : ℂ) := (base ω 0/1)^span ω 0 0*(∑' w,F.B.weightOf w) *
  Real.exp (-(min (ω*z.re) (c*z).re)/2)

lemma nonreal_near (hz : Zone F.A T c z) (hy : y ∈ J) (hc : Escape c) (hi : c.im ≠ 0) :
    ‖F.endpt ((c,z),y)-P.lead c y‖ ≤ P.errorBound c z := by
  let S : Finset Node := {(label ω 0 0,0)}
  have hs : F.keep S ((c,z),y) = P.lead c y := by
    unfold Family.keep S lead
    rw [Finset.sum_singleton,basis,Cluster.repeated]
    simp [value,label]
  rw [← hs]
  refine P.residue_estimate hy hz hi (base_one P.pos one_pos le_rfl 0) ?_ ?_
  · intro s hs w
    rw [Finset.mem_singleton.mp hs]; exact P.origin_guard hc w
  intro s w hs hh
  obtain ⟨i,j,he,hm⟩ := P.degree hs
  rw [total_expand,he] at hh
  change ω*j*z.re + (i:ℝ)*(c*z).re < min (ω*z.re) (c*z).re at hh
  have hv := mul_pos P.pos (hz.1.trans hz.2.2.1)
  have hu := hz.2.2.2.1
  have hx : i < 1 := Nat.cast_lt.mp (show (i:ℝ)<↑(1:ℕ) by
    rw [Nat.cast_one]
    exact lt_of_mul_lt_mul_right (by linarith [lt_of_lt_of_le hh (min_le_right _ _),mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hv.le]) hu.le)
  have hy' : j < 1 := Nat.cast_lt.mp (show (j:ℝ)<↑(1:ℕ) by
    rw [Nat.cast_one]
    exact lt_of_mul_lt_mul_right (by linarith [lt_of_lt_of_le hh (min_le_left _ _),mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hu.le]) hv.le)
  rw [show i=0 by omega,show j=0 by omega] at he
  exact Finset.mem_singleton.mpr (Prod.ext he (by change s.2=0; have := mem_degrees.mp hm; omega))

theorem near (hz : Zone F.A T c z) (hy : y ∈ J) (hc : 4 < c.re ∨ 4 < |c.im|) :
    ‖F.endpt ((c,z),y)-P.lead c y‖ ≤ P.errorBound c z := by
  by_cases hi : c.im ≠ 0
  · exact P.nonreal_near hz hy (hc.imp LT.lt.le LT.lt.le) hi
  have hi : c.im=0 := not_not.mp hi
  have hr : 4 < c.re := hc.resolve_right (by norm_num [hi])
  have he : ∀ᶠ d in 𝓝 c, Escape d :=
    (Complex.continuous_re.continuousAt.tendsto.eventually_const_lt hr).mono (fun _ h => .inl h.le)
  let g := fun t : ℝ => c+(t:ℂ)*Complex.I
  have h₀ : Tendsto g (𝓝[>] 0) (𝓝 c) := by
    have hh : Continuous g := by unfold g; fun_prop
    simpa only [g,Complex.ofReal_zero,zero_mul,add_zero] using (hh.tendsto 0).mono_left nhdsWithin_le_nhds
  have h₁ := h₀.prodMk_nhds (tendsto_const_nhds (x := z))
  have ha := (P.endpoint hz hy).1.continuousAt.tendsto.comp (h₁.prodMk_nhds tendsto_const_nhds)
  have hb := (P.pole_hol (s := (label ω 0 0,0)) hy (he.mono (fun _ h => P.origin_guard h))).continuousAt.tendsto.comp
    (h₀.prodMk_nhds tendsto_const_nhds)
  have hh : Continuous (fun c => P.errorBound c z) := by unfold errorBound; fun_prop
  refine le_of_tendsto_of_tendsto (ha.sub hb).norm ((hh.tendsto c).comp h₀) ?_
  filter_upwards [h₀.eventually he,h₁.eventually ((open_zone F.A T).mem_nhds hz),eventually_mem_nhdsWithin] with t hc hz ht
  exact P.nonreal_near hz hy hc (by simpa [g,hi,Complex.mul_im] using (show 0 < t from ht).ne')

end Scheme
end Rapid
end Hilbert16.Transfer.Cluster

