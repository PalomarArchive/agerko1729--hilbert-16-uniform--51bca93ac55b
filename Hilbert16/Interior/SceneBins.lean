module

public import Hilbert16.Interior.SceneNormal

@[expose] public section

/-! # Comparable and genuinely annular states (§12.19) -/

noncomputable section
open Set Filter
open scoped Topology ComplexConjugate
namespace Hilbert16.Interior.Scene
open Scalar Dulac

variable {α : Type} {U : Generic α} {V : α → Plane → Plane} {m : ℕ}

structure Monomial (U : Generic α) (V : α → Plane → Plane) where
  m : ℕ
  A : Field U m
  motion : A.trueFor V
  i : Fin (m+1)
  k : Fin (m+1)
  hn : Dominant A.state A.num i
  hd : Dominant A.state A.den k

namespace Field
variable (A : Field U m) (S : Scale A.clock)

def zoom : Field U m where
  clock := S.clock
  state := A.state.transform (RealExpr.const U 0) S.expr S.active
  gain z := (↑(S.ratio z/S.s z):ℂ)*A.gain z
  num z := dilate (A.num z) (S.s z)
  den z := dilate (A.den z) (S.s z)
  hg := (S.expr_ratio.div S.expr).expr.mul A.hg
  hn i := (A.hn i).mul (S.expr.expr.pow _)
  hd i := (A.hd i).mul (S.expr.expr.pow _)
  real := by
    filter_upwards [A.real] with z h
    exact ⟨by simp [h.1],fun i => by simp [dilate,h.2.1 i],fun i => by simp [dilate,h.2.2 i]⟩
  active := by
    filter_upwards [A.active,S.ratio_ne,S.active] with z hg hr hs
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_ne_zero hr hs)) hg

def bin := (A.zoom S).boost (Gain.one U) S.γ

theorem bin_state (x : Point α) : (A.bin S).state.sample x = A.state.sample x/S.s (project x) := by
  simp only [bin,boost,zoom,Coordinate.sample,Coordinate.transform_val,sub_zero]

theorem bin_true (h : A.trueFor V) : (A.bin S).trueFor V := by
  refine (A.zoom S).linear_boost (Gain.one U) S.γ
    (equation.transform h _ (RealExpr.const U 0) S.expr S.active ?_)
  filter_upwards [S.rate,S.active] with z hd hs t ht
  have hv : S.clock.offset z*(dx (fun _ => 0) z+dx S.s z*t)/S.s z = S.γ*t := by
    rw [show dx (fun _ => 0) z = 0 by simp [dx],zero_add,← mul_assoc,hd]
    field_simp
  simp only [zero_add,zoom,valid,linear,value,poly_dilate,← Complex.ofReal_mul,hv] at ht ⊢
  exact ⟨ht,by unfold Scale.ratio; ring⟩

theorem bin_separated (h : A.separated) : (A.bin S).separated := by
  filter_upwards [h,show ∀ᶠ x in U.filter, S.s (project x) ≠ 0 from S.active.filter_mono U.line_le] with x h hn
  rw [bin_state]
  have hh := h.rescale hn (one_ne_zero : (1:ℂ) ≠ 0)
  simp only [one_smul] at hh
  intro w hw
  exact hh w (by simpa only [bin,boost,zoom,eval_append] using hw)

theorem comparable (h : A.trueFor V) (ha : A.separated) (hc : Comparable A.state A.clock) : ready U V := by
  obtain ⟨S,l,hl,hs⟩ := hc
  exact (A.bin S).normal_node (A.bin_true S h) (A.bin_separated S ha) hl
    (hs.congr' (.of_forall fun x => (A.bin_state S x).symm))

theorem classify (h : A.trueFor V) (ha : A.separated) : ready U V ∨ Nonempty (Monomial U V) := by
  by_cases hn : ∀ᶠ z in U.line, A.num z ≠ 0
  swap
  · exact .inl (.inl (A.zero_case h ha hn))
  rcases split (D := A.state) A.clock A.hn hn with ⟨i,hi⟩|ht
  swap
  · exact .inl (A.comparable h ha ht)
  rcases split (D := A.state) A.clock A.hd (A.active_den ha) with ⟨k,hk⟩|ht
  · exact .inr ⟨⟨m,A,h,i,k,hi,hk⟩⟩
  exact .inl (A.comparable h ha ht)

end Field
end Hilbert16.Interior.Scene

