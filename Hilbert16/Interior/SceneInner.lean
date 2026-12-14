module

public import Hilbert16.Interior.SceneDrift
public import Hilbert16.Interior.SceneWeights

@[expose] public section

/-! # The annulus and the inner box at a depressed state -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene.Field
open Scalar

variable {α : Type} {U : Generic α} {m : ℕ} (A : Field U m) (b : ScalarAt α) (j : Fin m)

abbrev Lower := {k : Fin (m+1) // k < j.succ}

def start : Lower j := ⟨0,by simp⟩
def before : Lower j := ⟨j.castSucc,by simp⟩
instance : Nonempty (Lower j) := ⟨start j⟩

def gap (k : Lower j) := j.val+1-k.val.val

theorem gap_pos (k : Lower j) : 0 < gap j k := Nat.sub_pos_of_lt k.property

def low (k : Lower j) := if k.val = 0 then b else fun z => A.num z k.val

def negligible := ∀ k : Lower j, Tendsto
  (fun x => A.low b j k (project x) / (A.state.sample x:ℂ)^gap j k) U.filter (𝓝 0)

structure Inner extends Scene.Balance A.clock (A.low b j) (gap j) where
  position : ℝ
  state_limit : Tendsto (fun x => A.state.sample x/scale.s (project x)) U.filter (𝓝 position)

variable {A b j} (D : A.Depressed j)
include D in
theorem Depressed.locate (hb : Expr U b) (ht : Tendsto b U.line (𝓝 0)) :
    A.negligible b j ∨ Nonempty (A.Inner b j) := by
  have hx (k : Lower j) : Expr U (A.low b j k) := by
    unfold low
    split
    · exact hb
    exact A.hn k.val
  have hy (k : Lower j) : Tendsto (A.low b j k) U.line (𝓝 0) := by
    unfold low
    split
    · exact ht
    rw [← D.order.lower k.val k.property]
    exact tendsto_pi_nhds.mp D.num_limit k.val
  rcases balance A.clock _ _ (gap_pos j) hx hy with h|hh
  · left
    intro k
    have hv : ∀ᶠ x in U.filter, ∀ k, A.low b j k (project x) = 0 := h
    exact tendsto_const_nhds.congr' (hv.mono fun _ h => by simp only [h k,zero_div])
  obtain ⟨S⟩ := hh
  let r := fun x => S.scale.s (project x)/A.state.sample x
  by_cases hr : Tendsto r U.filter (𝓝 0)
  · left
    intro k
    have hh : Tendsto (fun x => A.low b j k (project x)/(S.scale.s (project x):ℂ)^gap j k)
        U.filter (𝓝 (S.coeff k)) := S.limit k
    have hl := hh.mul ((Complex.continuous_ofReal.continuousAt.tendsto.comp hr).pow (gap j k))
    rw [Complex.ofReal_zero,zero_pow (gap_pos j k).ne',mul_zero] at hl
    refine hl.congr' ?_
    filter_upwards [show ∀ᶠ x in U.filter, S.scale.s (project x) ≠ 0 from S.scale.active.filter_mono U.line_le]
      with x hn
    simp only [Function.comp_apply,r,Complex.ofReal_div,div_pow]
    exact div_mul_div_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hn))
  obtain ⟨_,t,ht⟩ := reciprocal_limit hr
  exact .inr ⟨⟨S,t,by simpa only [r,inv_div] using ht⟩⟩

end Hilbert16.Interior.Scene.Field
