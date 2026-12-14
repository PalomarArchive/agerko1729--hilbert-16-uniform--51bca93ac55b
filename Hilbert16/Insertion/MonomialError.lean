module

public import Hilbert16.Insertion.Support

@[expose] public section

/-! A two-sided moderate monomial changes by negligible relative error (§8.34). -/

noncomputable section
open Function Set Filter Topology Asymptotics
open scoped Classical
namespace Hilbert16.Insertion.System
open Flags Elimination
variable {α : Type} {D : System α} {ι : Type*} {l : Filter ι} {L : Floor l}
  {p q : ι → Space D.f} (ho : D.Ordered p l) (h : L.Negligible (fun i => q i - p i)) {a : Exponent (D.n+1)}

namespace Ordered
include ho

theorem support {j} (hj : ofLex a j ≠ 0) : (D.W.Z j ∘ p) =O[l] (D.W.charge a ∘ p) := by
  have hg (i) : Tendsto (D.W.Z i) (map p l) atTop := tendsto_map'_iff.mpr (ho.grows i.rev)
  have hs (i j) (hij : i < j) : D.W.Z j =o[map p l] D.W.Z i :=
    IsLittleO.of_bound fun _ hr => (ho.less (Fin.rev_lt_rev.mpr hij)).bound hr
  exact (D.W.support_bound hg hs hj).comp_tendsto tendsto_map

include h

theorem charge_error (hc : L.Moderate (D.W.charge a ∘ p)) :
    L.Negligible (fun i => D.W.charge a (q i) - D.W.charge a (p i)) := by
  simp only [Scales.charge,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  refine combination _ fun j hj => ?_
  exact D.node_error h ho j.rev (hc.of_bigO (ho.support hj))

theorem relative (hc : L.Moderate (D.W.charge a ∘ p)) :
    L.Negligible (fun i => D.W.monomial a (q i) / D.W.monomial a (p i) - 1) := by
  have ht := (ho.charge_error h hc).neg.exp_minus_one
  refine ht.congr (Eventually.of_forall fun i => ?_)
  simp only [Scales.monomial,← Real.exp_sub,neg_sub_neg,neg_sub]

theorem ratio (hc : L.Moderate (D.W.charge a ∘ p)) :
    Tendsto (fun i => D.W.monomial a (q i) / D.W.monomial a (p i)) l (𝓝 1) := by
  simpa only [sub_add_cancel,zero_add] using (ho.relative h hc).zero.add_const 1

theorem visible (hm : L.Moderate (D.W.monomial a ∘ p)) (hv : L.Visible (D.W.monomial a ∘ p)) :
    L.Visible (D.W.monomial a ∘ q) := hv.of_ratio (ho.ratio h (D.W.charge_bound hm hv)) one_ne_zero

theorem absolute (hm : L.Moderate (D.W.monomial a ∘ p)) (hv : L.Visible (D.W.monomial a ∘ p)) :
    L.Negligible (fun i => D.W.monomial a (q i) - D.W.monomial a (p i)) := by
  apply (ho.relative h (D.W.charge_bound hm hv)).product hm
  exact Eventually.of_forall fun i => by
    rw [comp_apply,← norm_mul,sub_mul,div_mul_cancel₀ _ (D.W.pos _ _).ne',one_mul]

end Ordered
end Hilbert16.Insertion.System
