module

public import Hilbert16.Insertion.Condition
public import Hilbert16.Insertion.RegularLift

@[expose] public section

/-! Power bounds on linear recovery through a change of variables. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16
open Elimination
variable {ι : Type*} {l : Filter ι} {L : Floor l}
variable {V E F U : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

theorem Elimination.Floor.Moderate.mul {f g : ι → ℝ} (h : L.Moderate f) (k : L.Moderate g) :
    L.Moderate (fun i => f i * g i) := h.product k (Eventually.of_forall fun _ => (norm_mul _ _).le)

omit [NormedSpace ℝ E] in
theorem Elimination.Floor.Moderate.pull {f : ι → E} {τ : Type*} {t : Filter τ} {σ : τ → ι}
    (hf : L.Moderate f) (hs : Tendsto σ t l) : (L.pull hs).Moderate (f ∘ σ) := by
  obtain ⟨n,c,hc,h⟩ := hf
  exact ⟨n,c,hc,hs.eventually h⟩

namespace Insertion
def Controls (L : Floor l) (J : ι → V →L[ℝ] E) (K : ι → V →L[ℝ] F) : Prop :=
  ∃ M : ι → ℝ, L.Moderate M ∧ ∀ᶠ i in l, 0 ≤ M i ∧ ∀ v, ‖K i v‖ ≤ M i * ‖J i v‖

namespace Controls
variable {J : ι → V →L[ℝ] E} {K : ι → V →L[ℝ] F} {T : ι → V →L[ℝ] U}

theorem refl (J : ι → V →L[ℝ] E) : Controls L J J :=
  ⟨fun _ => 1,Floor.moderate_const _,Eventually.of_forall fun _ => ⟨zero_le_one,fun _ => by rw [one_mul]⟩⟩

theorem congr (h : Controls L J K) {A : ι → V →L[ℝ] E} {B : ι → V →L[ℝ] F}
    (hJ : J =ᶠ[l] A) (hK : K =ᶠ[l] B) : Controls L A B := by
  obtain ⟨M,hM,h⟩ := h
  exact ⟨M,hM,(h.and (hJ.and hK)).mono fun _ hx => by rw [← hx.2.1,← hx.2.2]; exact hx.1⟩

theorem trans (h : Controls L J K) (k : Controls L K T) : Controls L J T := by
  obtain ⟨M,hM,h⟩ := h
  obtain ⟨N,hN,k⟩ := k
  refine ⟨_,hN.mul hM,?_⟩
  filter_upwards [h,k] with i hi hk
  exact ⟨mul_nonneg hk.1 hi.1,fun v => (hk.2 v).trans ((mul_le_mul_of_nonneg_left (hi.2 v) hk.1).trans_eq
    (mul_assoc _ _ _).symm)⟩

theorem post (h : Controls L J K) {A : ι → F →L[ℝ] U} (ha : L.Moderate A) :
    Controls L J (fun i => (A i).comp (K i)) :=
  h.trans ⟨_,ha.norm,Eventually.of_forall fun i => ⟨norm_nonneg _,fun v => (A i).le_opNorm (K i v)⟩⟩

theorem pre (h : Controls L J K) (A : ι → U →L[ℝ] V) :
    Controls L (fun i => (J i).comp (A i)) (fun i => (K i).comp (A i)) := by
  obtain ⟨M,hM,h⟩ := h
  exact ⟨M,hM,h.mono fun i hi => ⟨hi.1,fun v => hi.2 (A i v)⟩⟩

theorem pair (h : Controls L J K) (k : Controls L J T) : Controls L J (fun i => (K i).prod (T i)) := by
  obtain ⟨M,hM,h⟩ := h
  obtain ⟨N,hN,k⟩ := k
  refine ⟨_,hM.add hN,?_⟩
  filter_upwards [h,k] with i hi hk
  refine ⟨add_nonneg hi.1 hk.1,fun v => ?_⟩
  rw [Prod.norm_def]
  exact max_le ((hi.2 v).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hk.1) (norm_nonneg _)))
    ((hk.2 v).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hi.1) (norm_nonneg _)))

theorem pull {τ : Type*} {t : Filter τ} {σ : τ → ι} (h : Controls L J K) (hs : Tendsto σ t l) :
    Controls (L.pull hs) (J ∘ σ) (K ∘ σ) := by
  obtain ⟨M,hM,h⟩ := h
  exact ⟨_,hM.pull hs,hs.eventually h⟩

end Controls
end Insertion
end Hilbert16
