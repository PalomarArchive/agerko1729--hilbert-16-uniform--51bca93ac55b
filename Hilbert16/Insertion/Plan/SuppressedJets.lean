module

public import Hilbert16.Insertion.Plan.Squares
public import Hilbert16.Insertion.Plan.Suppressed

@[expose] public section

/-! # Suppression implies all orders of mixed jet vanishing -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {D : Chart} {L : HitFloor} {f g h : D.Scalar} {k : ℕ}

namespace Suppressed
variable {K : GraphRules} (d : K.Differential) (w : K.WidthRules) (hf : K.Signed D f)
include d w hf

theorem weight {a : Exponent D.n} (ha : 0 < a) (hm : L.Negligible (D.values (D.W.monomial a))) (k : ℕ) :
    Vanishes L D.box.atHit k (D.W.monomial a) := by
  induction k generalizing a with
  | zero => exact ⟨hm.moderate,hm.congr (.of_forall fun _ => (sub_zero _).symm)⟩
  | succ k ih =>
    let b := Scales.fraction a 2
    have hb : 0 < b := Scales.fraction_pos ha (by norm_num)
    have hu := ih hb (negligible_fraction hm (by norm_num : 0 < 2))
    have ht := (GraphRules.Leaf.weight hf hb.le).core d w
    have hv := hu.square (ht.self_jet D.box.hits (k+1))
    have he : D.W.monomial b * D.W.monomial b = D.W.monomial a :=
      funext fun z => (pow_two _).symm.trans (fraction_power D.W a (by norm_num : 0 < 2) z)
    rwa [he] at hv

theorem jets (h : Suppressed D L f) (k : ℕ) : Vanishes L D.box.atHit k f := by
  rcases h with h|⟨a,ha,hm,M,hM,hu⟩
  · refine (Jets.const (x:=D.box.atHit) (y:=D.box.atHit) (D:=L) (k:=k) (0:ℝ)).congr ?_ (.of_forall fun _ => .rfl)
    exact D.box.hits.eventually (eventually_bind.mp h.symm)
  have hb : D.box.BoundedValues (D.W.normalize a f) := by
    apply bounded_slice (M:=M)
    filter_upwards [(D.box.slice_limit D.box.b).eventually hu] with z hz
    rw [Scales.normalize,Pi.div_apply,abs_div,abs_of_pos (D.W.pos _ _),div_le_iff₀ (D.W.pos _ _)]
    exact hz
  have hv := d.core w (hf.normalize a) hb
  have he : D.W.monomial a * D.W.normalize a f = f :=
    funext fun z => mul_div_cancel₀ _ (D.W.pos _ _).ne'
  have ht := (weight d w hf ha hm k).multiply (hv.self_jet D.box.hits k)
  rwa [he] at ht

end Suppressed
end Hilbert16.Insertion
