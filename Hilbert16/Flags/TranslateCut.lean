module

public import Hilbert16.Flags.ScalarCrossing

@[expose] public section

/-! Signed exponents on each intermediate band can be shifted
by a single real number, chosen anew at each parent. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Transfer
open Expansion
namespace Support
variable (S : Support) (v : ℝ)

def translate : Support where
  set := {t | t-v ∈ S.set}
  finite d := by
    refine ((S.finite (d-v)).image (fun t => t+v)).subset ?_
    rintro t ⟨ht,hd⟩
    exact ⟨t-v,⟨ht,sub_le_sub_right hd v⟩,sub_add_cancel ..⟩

theorem translate_cut (d : ℝ) :
    (S.translate v).cut d = (S.cut (d-v)).image (fun t => t+v) := by
  ext t
  rw [mem_cut,Finset.mem_image]
  refine ⟨fun h => ⟨t-v,mem_cut.mpr ⟨h.1,sub_le_sub_right h.2 v⟩,sub_add_cancel ..⟩,?_⟩
  rintro ⟨s,hs,rfl⟩
  obtain ⟨hs,hu⟩ := mem_cut.mp hs
  exact ⟨by simpa [translate] using hs,le_sub_iff_add_le.mp hu⟩

theorem exists_translate : ∃ v,(S.translate v).set ⊆ Ici 0 ∧ (S.set ⊆ Ici 0 → v = 0) := by
  by_cases h : S.set ⊆ Ici 0
  · exact ⟨0,fun t ht => h (by simpa [translate] using ht),fun _ => rfl⟩
  obtain ⟨a,ha⟩ := S.finite.bddBelow
  exact ⟨-a,fun t ht => by change 0 ≤ t; linarith [ha ht],fun hh => (h hh).elim⟩

variable {S} {X : Type} {l : Filter X} {Z F : X → ℂ} {p : ℝ → X → ℂ}

theorem Transitions.translate (h : Transitions l (Complex.re ∘ Z) F S (fun t => weight Z (-t) * p t)) :
    Transitions l (Complex.re ∘ Z) (weight Z (-v) * F) (S.translate v) (fun t => weight Z (-t) * p (t-v)) := by
  intro d
  have hw : Estimate l (Complex.re ∘ Z) (weight Z (-v)) v := weight_bound (.of_forall fun _ => le_rfl)
  have ht := hw.mul (h (d-v))
  rw [add_sub_cancel,mul_sub,Finset.mul_sum] at ht
  have he : (∑ t ∈ (S.translate v).cut d,weight Z (-t) * p (t-v)) =
      ∑ t ∈ S.cut (d-v),weight Z (-v) * (weight Z (-t)*p t) := by
    rw [translate_cut,Finset.sum_image (fun _ _ _ _ h => add_right_cancel h)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [add_sub_cancel_right,← mul_assoc,weight_mul,neg_add_rev]
  rwa [he]

end Support
end Hilbert16.Transfer
