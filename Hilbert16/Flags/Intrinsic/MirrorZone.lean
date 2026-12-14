module

public import Hilbert16.Flags.TargetShape
public import Hilbert16.Passage.Collars

@[expose] public section

/-! Angular regions are invariant under reflection of the
point and its background value, with unchanged real rates. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags

lemma correction_re_conj (z : ℂ) (K : ℝ) :
    (correction K (conj z)).re = (correction K z).re := by
  by_cases h : z.arg = Real.pi
  · rw [conj_eq_iff_im.mpr (arg_eq_pi_iff.mp h).2]
  have he : correction K (conj z) = conj (correction K z) := by
    simp [correction,← exp_conj,log_conj _ h]
  rw [he,conj_re]

namespace Layout
variable {α : Type} {f : Frame α} {l : Filter α} {n : ℕ}
    {L : Layout f l n} {a : α} {b b' : Fin (n+1) → ℂ → ℂ} {s : ℂ} {A B p ε : ℝ}

structure MirrorMatch (L : Layout f l n) (a : α) (b b' : Fin (n+1) → ℂ → ℂ) (s : ℂ) : Prop where
  reflected : ∀ j,L.dep j → b' j (conj s) = conj (b j s)
  rate : ∀ j,L.rate a b' j s.re = L.rate a b j s.re

namespace MirrorMatch
variable (h : L.MirrorMatch a b b' s) (i : Fin (n+1))
include h

theorem path : L.path a b' i (conj s) = conj (L.path a b i s) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rw [L.path_rule a b' i (conj s),L.path_rule a b i s,← L.rule_conj]
    exact L.rule_congr (h.reflected i) fun j hj _ => ih j hj

theorem side : (L.sideFn a b' i A p (conj s)).re = (L.sideFn a b i A p s).re := by
  simp only [sideFn,h.path,exp_conj,← map_sum,sub_re,conj_re,correction_re_conj,
    mul_re,ofReal_im,zero_mul,sub_zero]

theorem angle : L.cosine a b' i (conj s) = L.cosine a b i s := by
  simp only [cosine,h.path,conj_im,Real.cos_neg]

theorem sector : L.FirstSector a b' B p i (conj s) ↔ L.FirstSector a b B p i s := by
  simp only [FirstSector,h.path,conj_im,abs_neg,conj_re,h.rate]

theorem collar : conj s ∈ L.goodCollar a b' i ε ↔ s ∈ L.goodCollar a b i ε := by
  simp only [goodCollar,mem_ofPred_eq,h.angle,h.path,conj_im,abs_neg,conj_re,h.rate]

theorem zone : conj s ∈ L.targetZone a b' A B p i ↔ s ∈ L.targetZone a b A B p i := by
  simp only [targetZone,mem_ofPred_eq,h.sector,h.side]

theorem core : conj s ∈ L.targetCore a b' B i ε ↔ s ∈ L.targetCore a b B i ε := by
  simp only [targetCore,mem_ofPred_eq,h.sector,conj_re,h.rate,h.angle]

theorem active : conj s ∈ L.targetActive a b' A B p i ε ↔ s ∈ L.targetActive a b A B p i ε := by
  simp only [targetActive,mem_ofPred_eq,h.zone,h.core]

end MirrorMatch
end Layout
end Hilbert16.Flags
