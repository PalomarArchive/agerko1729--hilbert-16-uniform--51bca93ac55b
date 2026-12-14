module

public import Hilbert16.Flags.ShiftBackground

@[expose] public section

/-! A displacement smaller than every product of inverse
dependent scales survives the triangular logarithmic recursion. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion
variable {ι I : Type} (l : Filter ι) (Z : I → ι → ℝ)

def OffsetDecay (f : ι → ℝ) :=
  ∀ s : List I,Tendsto (fun w => (s.map (fun i => Z i w)).prod * f w) l (𝓝 0)

namespace OffsetDecay
variable {l Z} {f g : ι → ℝ}

lemma limit (h : OffsetDecay l Z f) : Tendsto f l (𝓝 0) := by simpa using h []
lemma zero : OffsetDecay l Z 0 := fun _ => by simp only [Pi.zero_apply,mul_zero]; exact tendsto_const_nhds

lemma congr (h : OffsetDecay l Z f) (he : f =ᶠ[l] g) : OffsetDecay l Z g :=
  fun s => (h s).congr' (he.mono fun _ hw => by rw [hw])

lemma sum {J : Type} {F : J → ι → ℝ} (t : Finset J) (h : ∀ j ∈ t,OffsetDecay l Z (F j)) :
    OffsetDecay l Z (∑ j ∈ t,F j) := by
  intro s
  simpa only [Finset.sum_const_zero,Finset.sum_apply,Finset.mul_sum] using
    (tendsto_finsetSum t (fun i hi => h i hi s))

lemma add (h : OffsetDecay l Z f) (hg : OffsetDecay l Z g) : OffsetDecay l Z (f+g) := fun s => by
  simpa only [Pi.add_apply,mul_add,add_zero] using (h s).add (hg s)

lemma mul (h : OffsetDecay l Z f) {a} (hg : Tendsto g l (𝓝 a)) : OffsetDecay l Z (f*g) := fun s => by
  simpa only [Pi.mul_apply,mul_assoc,zero_mul] using (h s).mul hg

lemma smul (h : OffsetDecay l Z f) (c : ℝ) : OffsetDecay l Z (c • f) :=
  (h.mul (tendsto_const_nhds (x := c))).congr (.of_forall fun _ => mul_comm _ _)

lemma scale (h : OffsetDecay l Z f) (i : I) : OffsetDecay l Z (Z i * f) := fun s => by
  simpa only [List.map_cons,List.prod_cons,Pi.mul_apply,mul_assoc,mul_left_comm] using h (i :: s)

lemma exp (h : OffsetDecay l Z f) : OffsetDecay l Z (fun w => Real.exp (f w)-1) := by
  intro s
  have ht := (h s).norm.const_mul 2
  rw [norm_zero,mul_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [(h.limit.norm.eventually_le_const (by simp : ‖(0:ℝ)‖ < 1))] with w hw
  have he : ‖Real.exp (f w) - 1‖ ≤ 2*‖f w‖ := by
    have hv := Complex.norm_exp_sub_one_le (x := (f w : ℂ)) (by simpa using hw)
    simpa only [← Complex.ofReal_exp,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real] using hv
  rw [norm_mul,norm_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left he (norm_nonneg _)

lemma pull {β : Type} {m : Filter β} {g : β → ι} (h : OffsetDecay l Z f) (ht : Tendsto g m l) :
    OffsetDecay m (fun i => Z i ∘ g) (f ∘ g) := fun s => (h s).comp ht

end OffsetDecay
end Hilbert16.Insertion


