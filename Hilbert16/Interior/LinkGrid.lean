module

public import Hilbert16.Interior.BridgeSupply
public import Hilbert16.Transfer.Layer.Profiles
public import Hilbert16.Transfer.Charts.Extension

@[expose] public section

/-! # A common rate for rational endpoint layers -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Links
open Transfer

variable {n : ℕ}

theorem common {I : Type} [Fintype I] (r : I → ℝ) (h : ∀ i, Bridge.rational (r i)) (hp : ∀ i, 0 < r i) :
    ∃ s > (0:ℝ), ∃ k : I → ℕ, ∀ i, 0 < k i ∧ r i = k i*s := by
  classical
  choose q hq using h
  let d := ∏ i, (q i).den
  have hd : 0 < d := Finset.prod_pos fun i _ => (q i).den_pos
  have hR : (0:ℝ) < d := by exact_mod_cast hd
  have he (i) : ∃ k : ℕ, 0 < k ∧ r i = k*(d:ℝ)⁻¹ := by
    obtain ⟨a,ha⟩ := Finset.dvd_prod_of_mem (fun j => (q j).den) (Finset.mem_univ i)
    change d = (q i).den*a at ha
    have hz : r i*d = ((q i).num*(a:ℤ):ℤ) := by
      have h₀ : ((q i).den:ℝ) ≠ 0 := by exact_mod_cast (q i).den_pos.ne'
      rw [hq i,Rat.cast_def,ha,Nat.cast_mul,← mul_assoc,div_mul_cancel₀ _ h₀,Int.cast_mul,Int.cast_natCast]
    let j := (q i).num*(a:ℤ)
    have hj : 0 < j := by exact_mod_cast hz ▸ mul_pos (hp i) hR
    refine ⟨j.toNat,by omega,(eq_mul_inv_iff_mul_eq₀ hR.ne').mpr ?_⟩
    rw [hz]
    exact_mod_cast (Int.toNat_of_nonneg hj.le).symm
  choose k hk using he
  exact ⟨(d:ℝ)⁻¹,inv_pos.mpr hR,k,hk⟩

structure Unit (E : Profile n) where
  s : ℝ
  pos : 0 < s
  k : Fin n → ℕ
  positive : ∀ i, 0 < k i
  rate : ∀ i, E.r i = k i*s

theorem unit {E : Profile n} (h : Bridge.listed E) : Nonempty (Unit E) := by
  obtain ⟨s,hs,k,hk⟩ := common E.r h E.positive
  exact ⟨⟨s,hs,k,fun i => (hk i).1,fun i => (hk i).2⟩⟩

namespace Unit

variable {E : Profile n} (G : Unit E)

def weights : Layer.Weights (Fin n) := ⟨fun i => !E.endAt i,G.k,fun i => (G.positive i).ne'⟩

theorem path {Y : Type} {v : Y → Fin n → ℂ} {y : Layer.Param Y} {a : Amplitudes n}
    (ha : ∀ i, v y.1.1 i = a i) (L t : ℝ) :
    G.weights.layers v (Layer.path y (↑(G.s*L)) t) = fun i => (E.val a L t i:ℂ) := by
  ext i
  rw [Layer.Weights.layers_path,ha]
  unfold Profile.val layer
  rw [G.rate]
  cases h : E.endAt i <;> simp [weights,h,side,Complex.ofReal_exp,mul_assoc]

end Unit
end Hilbert16.Interior.Links

