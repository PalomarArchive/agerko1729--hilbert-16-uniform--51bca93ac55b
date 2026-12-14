module

public import Hilbert16.Interior.BoxSimple

@[expose] public section

/-! # Depressing a limiting multiple root with a real moving center -/

noncomputable section
open Set Filter
open scoped Topology ComplexConjugate
namespace Hilbert16.Interior.Scene
open Scalar

variable {α : Type} {U : Generic α} {m : ℕ} {a b : Line α → Coeff m}

theorem Expr.cross (ha : ∀ i, Expr U (fun z => a z i)) (hb : ∀ i, Expr U (fun z => b z i))
    (k : Fin (m+1)) (l : Fin (m+m+1)) : Expr U (fun z => Scalar.cross (a z) (b z) k l) := by
  refine fun_sum _ fun i => fun_sum _ fun j => ?_
  split
  · exact ((ha i).mul (hb j)).mul (const U _)
  exact const U 0

theorem Expr.capPoly (ha : ∀ i, Expr U (fun z => a z i)) (hb : ∀ i, Expr U (fun z => b z i))
    (k : Fin (m+1)) (l : Fin (m+m+1)) : Expr U (fun z => Scalar.capPoly (a z) (b z) k l) :=
  (cross hb ha k l).sub (cross ha hb k l)

theorem Expr.cap (ha : ∀ i, Expr U (fun z => a z i)) (hb : ∀ i, Expr U (fun z => b z i))
    {c : ScalarAt α} (hc : Expr U c) (k : Fin (m+1)) : Expr U (fun z => Scalar.cap (a z) (b z) (c z) k) :=
  ((eval hb hc).mul (shift ha hc k)).sub ((eval ha hc).mul (shift hb hc k))

theorem RealVector.cross {a b : Coeff m} (ha : RealVector a) (hb : RealVector b) (k : Fin (m+1)) :
    RealVector (Scalar.cross a b k) := by
  intro i
  unfold RealVector at ha hb
  simp only [Scalar.cross,map_sum,apply_ite,map_mul,map_zero,map_natCast,ha,hb]

theorem RealVector.capPoly {a b : Coeff m} (ha : RealVector a) (hb : RealVector b) (k : Fin (m+1)) :
    RealVector (Scalar.capPoly a b k) := by
  intro i
  rw [Scalar.capPoly,Pi.sub_apply,map_sub,hb.cross ha k i,ha.cross hb k i]

theorem continuous_cross (k : Fin (m+1)) : Continuous (fun v : Coeff m × Coeff m => cross v.1 v.2 k) := by
  refine continuous_pi fun l => continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  split <;> fun_prop

theorem continuous_capPoly (k : Fin (m+1)) : Continuous (fun v : Coeff m × Coeff m => capPoly v.1 v.2 k) :=
  ((continuous_cross k).comp (continuous_snd.prodMk continuous_fst)).sub (continuous_cross k)

theorem candidate (ha : ∀ i, Expr U (fun z => a z i)) (hb : ∀ i, Expr U (fun z => b z i))
    (hr : ∀ᶠ z in U.line, RealVector (a z) ∧ RealVector (b z))
    {n d : Coeff m} (hn : Tendsto a U.line (𝓝 n)) (hd : Tendsto b U.line (𝓝 d)) {y : ℝ}
    (h₀ : poly n y = 0) (h₁ : deriv (poly n) y = 0) (hd₀ : poly d y ≠ 0)
    (j : Fin m) (hl : shift n y j.castSucc = 0) (hu : shift n y j.succ ≠ 0) :
    ∃ c : Line α → ℝ, Expr U (fun z => (c z:ℂ)) ∧ Tendsto c U.line (𝓝 y) ∧
      ∀ᶠ z in U.base, cap (a z) (b z) (c z) j.castSucc = 0 := by
  obtain ⟨he,hs⟩ := cap_simple n d j y h₀ h₁ hd₀ hl hu
  have hlim : Tendsto (fun z => capPoly (a z) (b z) j.castSucc) U.line (𝓝 (capPoly n d j.castSucc)) := by
    have ht := ((continuous_capPoly j.castSucc).tendsto (n,d)).comp (hn.prodMk_nhds hd)
    simpa only [Function.comp_def] using ht
  have hvec : ∀ᶠ z in U.line, RealVector (capPoly (a z) (b z) j.castSucc) := hr.mono fun _ h => h.1.capPoly h.2 j.castSucc
  obtain ⟨c,hc,ht,hv⟩ := simple (U := U) (b := capPoly n d j.castSucc) (y := y) (a := fun z => capPoly (a z) (b z) j.castSucc)
    (Expr.capPoly ha hb j.castSucc) hvec
    hlim he hs
  exact ⟨c,hc,ht,hv.mono fun _ h => (capPoly_eval _ _ j.castSucc _).symm.trans h⟩

end Hilbert16.Interior.Scene
