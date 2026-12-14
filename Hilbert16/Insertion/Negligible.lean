module

public import Hilbert16.Insertion.MonomialError

@[expose] public section

/-!
# Absolute comparison of all bounded monomials

This holds on an arbitrary filter, including the joint
filter of Taylor depths and anchors. Visibility on a finer
ultrafilter at either endpoint is sufficient.
-/

noncomputable section
open Function Set Filter Topology Asymptotics
open scoped Classical
namespace Hilbert16
open Elimination Flags

theorem Elimination.Floor.ultra {ι E : Type*} [NormedAddCommGroup E]
    {u : Ultrafilter ι} (L : Floor (u : Filter ι)) (f : ι → E) : L.Visible f ∨ L.Negligible f := by
  by_cases h : L.Negligible f
  · exact .inr h
  unfold Floor.Negligible at h
  push Not at h
  obtain ⟨n,hn⟩ := h
  left
  refine ⟨n,1,one_pos,?_⟩
  filter_upwards [hn] with i hi
  simpa only [one_mul] using hi.le

namespace Insertion.System.Ordered
variable {ι : Type*} {l k : Filter ι} {α : Type} {D : System α}
  {p q : ι → Space D.f} {a : Exponent (D.n+1)} {L : Floor l}

theorem mono (h : D.Ordered p l) (hk : k ≤ l) : D.Ordered p k :=
  ⟨fun i => (h.grows i).mono_left hk,fun hij => (h.less hij).mono hk⟩

theorem bounded (h : D.Ordered p l) (ha : 0 ≤ a) : L.Moderate (D.W.monomial a ∘ p) := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [D.W.one]
    exact Floor.moderate_const (1:ℝ)
  obtain ⟨i,hi,hp⟩ := ha
  change 0 < ofLex a i at hp
  have hs (j : Fin (D.n+1)) (hj : j ≠ i) (hn : ofLex a j ≠ 0) : D.W.Z j =o[map p l] D.W.Z i := by
    rcases lt_or_gt_of_ne hj with he | he
    · exact (hn (hi j he).symm).elim
    exact IsLittleO.of_bound fun _ hr => (h.less (Fin.rev_lt_rev.mpr he)).bound hr
  have ht : Tendsto (D.W.charge a) (map p l) atTop := by
    have hg : Tendsto (D.W.Z i) (map p l) atTop := tendsto_map'_iff.mpr (h.grows i.rev)
    apply grows_of_remainder hg hp
    simpa only [Scales.charge,add_zero] using dominant_sum (b := 0) (isLittleO_zero _ _) hs
  exact Floor.moderate_of_limit (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (ht.comp tendsto_map)))

theorem error (hp : D.Ordered p l) (hq : D.Ordered q l) (h : L.Negligible (fun i => q i - p i))
    (ha : 0 ≤ a) : L.Negligible (fun i => D.W.monomial a (q i) - D.W.monomial a (p i)) := by
  intro n
  refine mem_iff_ultrafilter.mpr fun u hu => ?_
  let R : Floor (u : Filter ι) := ⟨L.r,hu L.pos,L.zero.mono_left hu⟩
  have he : R.Negligible (fun i => q i - p i) := fun k => hu (h k)
  have hx := hp.mono hu
  have hy := hq.mono hu
  suffices hh : R.Negligible (fun i => D.W.monomial a (q i) - D.W.monomial a (p i)) from hh n
  rcases R.ultra (D.W.monomial a ∘ p) with hv | hn
  · exact hx.absolute he (hx.bounded ha) hv
  rcases R.ultra (D.W.monomial a ∘ q) with hv | hk
  · have hb : R.Negligible (fun i => p i - q i) := by simpa only [neg_sub] using he.neg
    exact ((hy.visible hb (hy.bounded ha) hv).not_negligible hn).elim
  simpa only [comp_apply,sub_eq_add_neg] using hk.add hn.neg

theorem negligible (hp : D.Ordered p l) (hq : D.Ordered q l) (h : L.Negligible (fun i => q i - p i))
    (ha : 0 ≤ a) (hn : L.Negligible (D.W.monomial a ∘ p)) : L.Negligible (D.W.monomial a ∘ q) :=
  ((hp.error hq h ha).add hn).congr (Eventually.of_forall fun _ => sub_add_cancel _ _)

end Insertion.System.Ordered
end Hilbert16
