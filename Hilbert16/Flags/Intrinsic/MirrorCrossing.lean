module

public import Hilbert16.Flags.Intrinsic.MirrorTree
public import Hilbert16.Flags.Intrinsic.JunctionRestriction

@[expose] public section

/-! A transition and its reflection imply the transition
test for the symmetric mean. -/

noncomputable section
open Function Set Filter Topology
open scoped ComplexConjugate
namespace Hilbert16.Flags.Junction
open Transfer Expansion
variable {ι : Type} {n q : ℕ} (j : Junction n (ι→ℂ)) (a b : ℂ) (d : ℝ)
  (U : Tree n (ι→ℂ) (q+1))

def reflect : Junction n (ι→ℂ) where
  ι := j.ι
  l := j.l
  before := star ∘ j.before
  after := star ∘ j.after
  phase := conj ∘ j.phase
  large := j.large

def strict (q : ℕ) := ∀ᶠ x in j.l,q = 0 → ((j.after x).1 0).im ≠ 0

lemma mix_error (x : j.ι) (hx : q=0 → ((j.after x).1 0).im ≠ 0) :
    Tree.crossingError j.before j.after j.phase (U.reflectMix a b) d x =
    a*Tree.crossingError j.before j.after j.phase U d x +
      b*conj (Tree.crossingError (star ∘ j.before) (star ∘ j.after) (conj ∘ j.phase) U d x) := by
  simp only [Tree.crossingError,Collars.errorAt,comp_apply,Pi.sub_apply,Finset.sum_apply,Pi.mul_apply,weight,
    Tree.reflectMix_support,Tree.reflectMix_next,Tree.reflectMix_root,map_sub,map_sum,map_mul,
    ← Complex.exp_conj,Complex.conj_ofReal,Complex.conj_conj]
  simp only [Tree.reflectMix_at _ _ _ _ hx,mul_sub,Finset.mul_sum,mul_add,Finset.sum_add_distrib]
  simp only [mul_left_comm _ a,mul_left_comm _ b]
  ring

private lemma weighted {β : Type} {l : Filter β} {V : β → ℝ} {F : β → ℂ} {d : ℝ}
    (c : ℂ) (hf : Expansion.Estimate l V F d) : Expansion.Estimate l V (fun x => c*F x) d := by
  have hc : Expansion.Estimate l V (fun _ => c) 0 := ⟨‖c‖,.of_forall fun x => by
    rw [zero_mul,sub_zero]; linarith [Real.add_one_le_exp ‖c‖]⟩
  have hh := hc.mul hf
  rw [zero_add] at hh
  exact hh

variable {j U}
theorem crosses.reflectMix (h : j.crosses U) (hs : j.reflect.crosses U) (hj : j.strict q) :
    j.crosses (U.reflectMix a b) := by
  refine (Tree.crossing_iff _ _ _).mpr fun d => ?_
  have hf := (Tree.crossing_iff _ _ _).mp h d
  obtain ⟨C,hC⟩ := (Tree.crossing_iff _ _ _).mp hs d
  have hk : Expansion.Estimate j.l (fun x => (j.phase x).re) (fun x =>
      conj (Tree.crossingError (star ∘ j.before) (star ∘ j.after) (conj ∘ j.phase) U d x)) d :=
    ⟨C,hC.mono fun _ hu => by rw [Complex.norm_conj];exact hu⟩
  obtain ⟨D,hD⟩ := (weighted a hf).add (weighted b hk)
  refine ⟨D,?_⟩
  filter_upwards [hD,hj] with x hd hx
  rw [j.mix_error a b d U x hx]
  exact hd

end Hilbert16.Flags.Junction
