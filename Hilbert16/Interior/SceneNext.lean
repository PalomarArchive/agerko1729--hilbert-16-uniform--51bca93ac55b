module

public import Hilbert16.Interior.SceneDegrees

@[expose] public section

/-! # The only retained order has bounded new gain -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene.Field
open Scalar Dulac

variable {α : Type} {U : Generic α} {m : ℕ} {A : Field U m}
  {V : α → Plane → Plane} {γ : ℝ} {j : Fin m}

def bounded (A : Field U m) := ∃ l, Tendsto A.gain U.line (𝓝 l)

theorem Node.next (N : Node A) (hj : 0 < j.val) (hn : Reduced N.n j) (hd : N.d = ones m)
    (he : equation V A.clock A.state (A.linear γ) A.valid) :
    ∃ (n : ℕ) (B : Field U n) (L : Node B) (i : Fin (n+1)),
      B.trueFor V ∧ Order (shift L.n L.y) i ∧
        (i.val < j.val+1 ∨ i.val = j.val+1 ∧ B.bounded ∧ ¬ Tendsto A.gain U.line (𝓝 0)) := by
  by_cases hz : γ = 0
  · obtain ⟨i,hi⟩ := exists_order (shift_nonzero N.nonzero N.y)
    have hh := hn.toLeading.drop (j := j.castSucc) rfl hn.penultimate hn.lower _ hi
    refine ⟨m,A,N,i,he.restrict ?_,hi,.inl hh⟩
    exact .of_forall fun z t ht => ⟨ht,by simp [linear,hz]⟩
  have hc := Complex.ofReal_ne_zero.mpr hz
  by_cases ha : Tendsto A.gain U.line (𝓝 0)
  · let G := Gain.one U
    have h₁ : Tendsto (fun z => A.gain z/G.cost z) U.line (𝓝 0) := by simpa [G,Gain.one] using ha
    have h₂ : Tendsto (fun z => (γ:ℂ)/G.cost z) U.line (𝓝 (γ:ℂ)) := by simp [G,Gain.one]
    have hl : Leading (boosted N.n N.d 0 γ) (Fin.succ 0) := by rw [hd]; exact small_boost hc _
    let L := N.boost G γ h₁ h₂ hl.nonzero
    obtain ⟨i,hi⟩ := exists_order (shift_nonzero L.nonzero L.y)
    have ho : i.val ≤ 1 := hl.bound _ hi
    exact ⟨m+1,A.boost G γ,L,i,A.linear_boost G γ he,hi,.inl (by omega)⟩
  obtain ⟨_,l,ht⟩ := reciprocal_limit ha
  let G := A.cost
  have h₁ : Tendsto (fun z => A.gain z/G.cost z) U.line (𝓝 1) :=
    tendsto_const_nhds.congr' ((A.active.filter_mono U.line_le).mono fun _ h => (div_self h).symm)
  have h₂ : Tendsto (fun z => (γ:ℂ)/G.cost z) U.line (𝓝 ((γ:ℂ)*l)) := by
    simpa only [G,cost,div_eq_mul_inv] using ht.const_mul (γ:ℂ)
  have hl : Leading (boosted N.n N.d 1 ((γ:ℂ)*l)) j.succ.castSucc := by
    rw [hd]
    exact hn.toLeading.correct (Nat.succ_lt_succ hj) _
  let L := N.boost G γ h₁ h₂ hl.nonzero
  obtain ⟨i,hi⟩ := exists_order (shift_nonzero L.nonzero L.y)
  refine ⟨m+1,A.boost G γ,L,i,A.linear_boost G γ he,hi,?_⟩
  rcases lt_or_eq_of_le (show i.val ≤ j.val+1 from hl.bound _ hi) with hi'|hi'
  · exact .inl hi'
  have hm : l ≠ 0 := by
    intro he'
    change Order (shift (boosted N.n N.d 1 ((γ:ℂ)*l)) N.y) i at hi
    rw [hd,he',mul_zero] at hi
    exact (hn.append_drop _ hi).ne hi'
  have hv : Tendsto A.gain U.line (𝓝 l⁻¹) := by simpa only [inv_inv] using ht.inv₀ hm
  exact .inr ⟨hi',⟨_,hv⟩,ha⟩

end Hilbert16.Interior.Scene.Field

