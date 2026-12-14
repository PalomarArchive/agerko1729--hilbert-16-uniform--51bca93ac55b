module

public import Hilbert16.Flags.TestRequest

@[expose] public section

/-! Small jets and the target error control the entire
interpolant, uniformly on a unit strip. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Gaussian.Request
open Complexify
variable {ι β : Type} [Fintype ι] {n : ℕ} {m : Filter β}
  {Q : β → Request ι n} {y : ι → ℝ} {C : ℝ}

structure Receding (Q : β → Request ι n) (y : ι → ℝ) (C : ℝ) (m : Filter β) : Prop where
  value : Tendsto (fun x => (Q x).center) m (𝓝 y)
  jets : Tendsto (fun x => (Q x).jets) m (𝓝 0)
  height : Tendsto (fun x => (Q x).place.im) m (𝓝 0)
  accurate : ∀ᶠ x in m,(Q x).close C

namespace Receding
variable (h : Receding Q y C m)
include h

lemma scalar (i : ι) : Adjusted.Shrinking (fun x => (Q x).scalar y 1 i) (y i) 1 C m := by
  refine ⟨le_rfl,.of_forall fun _ => ⟨rfl,⟨zero_lt_one,le_rfl⟩,rfl⟩,h.accurate.mono fun x hx =>
    (Q x).accurate y 1 one_ne_zero hx i,h.height,?_,?_⟩
  · have ht := (tendsto_pi_nhds.mp h.value i).sub_const (y i)
    rw [sub_self] at ht
    exact ht
  exact tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h.jets j) i

theorem uniform (k : ℕ) {ε : ℝ} (he : 0 < ε) : ∀ᶠ x in m,∀ z : ℂ,|z.im| ≤ 1 →
    ‖(Q x).path y 1 k z - (if k = 0 then lift y else 0)‖ < ε := by
  filter_upwards [eventually_all.mpr fun i => (h.scalar i).tube k he] with x hx z hz
  refine (pi_norm_lt_iff he).mpr fun i => ?_
  simpa only [path,Pi.sub_apply,ite_apply,Pi.zero_apply,Complexify.lift] using hx i z hz

theorem in_strip {S : Set (ι → ℂ)} (hs : S ∈ 𝓝 (lift y)) :
    ∀ᶠ x in m,∀ z : ℂ,|z.im| ≤ 1 → (Q x).path y 1 0 z ∈ S := by
  obtain ⟨ε,he,hε⟩ := Metric.mem_nhds_iff.mp hs
  filter_upwards [h.uniform 0 he] with x hx z hz
  exact hε (by simpa only [Metric.mem_ball,dist_eq_norm,ite_true] using hx z hz)

lemma bounded_speed : ∀ᶠ x in m,∀ z : ℂ,|z.im| ≤ 1 → ‖(Q x).path y 1 1 z‖ ≤ 1 := by
  filter_upwards [h.uniform 1 one_pos] with x hx z hz
  simpa only [Nat.one_ne_zero,ite_false,sub_zero] using (hx z hz).le

end Receding
end Hilbert16.Flags.Gaussian.Request
