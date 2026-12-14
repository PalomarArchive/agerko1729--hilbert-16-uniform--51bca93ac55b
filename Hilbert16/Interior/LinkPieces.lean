module

public import Hilbert16.Interior.LinkClock
public import Hilbert16.Interior.LinkGrid

@[expose] public section

/-! # Uniform-time subdivision of a profile -/

noncomputable section
open Set Function Filter Topology
namespace Hilbert16.Interior
namespace Bridge
variable {n : ℕ} {z : ℕ → Fin n → ℝ} {C : Elimination.Flagged z} {f : C.box.Scalar}

def Clock.scale (H : Clock C f) {s : ℝ} (hs : 0 < s) : Clock C (fun w => s*f w) where
  a i := s * H.a i
  support i h := H.support i (right_ne_zero_of_mul h)
  r := H.r
  pos := mul_pos hs H.pos
  u := s • H.u
  c := s * H.c
  equal w := by
    rw [H.equal,mul_add,mul_add,mul_add,Finset.mul_sum]
    simp only [mul_assoc,smul_apply,smul_eq_mul]

end Bridge
namespace Profile
variable {n : ℕ} (E : Profile n)

def cut (a : Amplitudes n) (L u d : ℝ) (i : Fin n) := E.val a L (if E.endAt i then u else u+d) i

theorem val_cut (a : Amplitudes n) (L u d t : ℝ) :
    E.val (E.cut a L u d) (d*L) t = E.val a L (u+d*t) := by
  funext i
  simp only [val,cut,layer,mul_assoc,← Real.exp_add]
  cases E.endAt i <;> simp only [side,Bool.false_eq_true,↓reduceIte] <;> congr 2 <;> ring

theorem norm_cut (a : Amplitudes n) {L u d : ℝ} (hL : 0 ≤ L) (hu : u ∈ Time) (hd : u+d ∈ Time) :
    ‖E.cut a L u d‖ ≤ ‖a‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg a)).mpr
  intro i
  have h : (if E.endAt i then u else u+d) ∈ Time := by split <;> assumption
  exact (norm_le_pi_norm (E.val a L _) i).trans (E.norm_val_le a hL h)

end Profile
end Hilbert16.Interior
