module

public import Hilbert16.Insertion.Jacobian

@[expose] public section

/-! Combining and composing inverse estimates for pairs of outputs. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion
open Elimination
variable {ι : Type*} {l : Filter ι} {L : Floor l}
variable {V E F U : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

theorem BoundedSlope.moderate {s : Filter V} {f : V → E} (h : BoundedSlope s f)
    {p : ι → V} (hp : Tendsto p l s) : L.Moderate (fderiv ℝ f ∘ p) :=
  Floor.moderate_of_bounded (hp.eventually h.bound.choose_spec.2)

namespace Controls
variable {J : ι → V →L[ℝ] E} {K : ι → V →L[ℝ] F} {T : ι → V →L[ℝ] U}

theorem fst (J : ι → V →L[ℝ] E) (K : ι → V →L[ℝ] F) : Controls L (fun i => (J i).prod (K i)) J :=
  ⟨_,Floor.moderate_const 1,Eventually.of_forall fun _ => ⟨zero_le_one,fun _ => by rw [one_mul]; exact le_max_left _ _⟩⟩

theorem snd (J : ι → V →L[ℝ] E) (K : ι → V →L[ℝ] F) : Controls L (fun i => (J i).prod (K i)) K :=
  ⟨_,Floor.moderate_const 1,Eventually.of_forall fun _ => ⟨zero_le_one,fun _ => by rw [one_mul]; exact le_max_right _ _⟩⟩

theorem linear (h : Controls L J K) (A : F →L[ℝ] U) : Controls L J (fun i => A.comp (K i)) :=
  h.post (Floor.moderate_const A)

theorem reconstruct (h : Controls L J K) (g : Controls L J T)
    (A : F × U →L[ℝ] V) (he : ∀ᶠ i in l, ∀ v, A (K i v,T i v) = v) :
    Controls L J (fun _ => ContinuousLinearMap.id ℝ V) :=
  ((h.pair g).linear A).congr .rfl (he.mono fun _ hh => ContinuousLinearMap.ext hh)

theorem recover {A : ι → U →L[ℝ] F} (ha : Controls L A (fun _ => ContinuousLinearMap.id ℝ U))
    (h : Controls L J (fun i => (A i).comp (T i))) : Controls L J T :=
  h.trans (ha.pre T)

theorem injective (h : Controls L J (fun _ => ContinuousLinearMap.id ℝ V)) :
    ∀ᶠ i in l, Injective (J i) := by
  obtain ⟨_,_,h⟩ := h
  filter_upwards [h] with i hi x y he
  have ht := hi.2 (x-y)
  simp only [ContinuousLinearMap.id_apply,map_sub,he,sub_self,norm_zero,mul_zero] at ht
  exact sub_eq_zero.mp (norm_le_zero_iff.mp ht)

theorem inverse {A : ι → E →L[ℝ] V} (h : Controls L J (fun _ => ContinuousLinearMap.id ℝ V))
    (ha : ∀ᶠ i in l, RightInverse (A i) (J i)) : L.Moderate A := by
  obtain ⟨M,hM,h⟩ := h
  refine hM.of_le ?_
  filter_upwards [h,ha] with i hi ha
  rw [Real.norm_of_nonneg hi.1]
  refine (A i).opNorm_le_bound hi.1 fun v => ?_
  have he := hi.2 (A i v)
  rwa [ContinuousLinearMap.id_apply,ha] at he

end Controls
end Hilbert16.Insertion
