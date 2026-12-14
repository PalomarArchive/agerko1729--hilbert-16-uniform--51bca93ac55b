module

public import Hilbert16.Transfer.Root.Walk
public import Hilbert16.Interior.LinkGrid

@[expose] public section

/-! Matching all analytic slow profiles with a single root mesh. -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour
variable {e : Bool} {C d κ : ℝ} {v : Site} (h : Admissible e C v)

open Transfer.Sector.Root
variable {n : ℕ} {E : Profile n} {up : Bool} {U : Mesh (Fin n)}

structure Assigned (E : Profile n) (up : Bool) (U : Mesh (Fin n)) : Prop where
  direction : U.up = up
  left : ∀ i,U.left i=Links.Action.inner up (E.endAt i)
  rates : ∀ i,U.s*U.k i=E.r i

theorem assigned (up : Bool) (h : Bridge.listed E) : ∃ U, Assigned E up U := by
  let r : Option (Fin n) → ℝ := fun i => i.elim 1 E.r
  have hp : ∀ i, 0 < r i := by
    rintro (_|i)
    · exact zero_lt_one
    exact E.positive i
  have hr : ∀ i, Bridge.rational (r i) := by
    rintro (_|i)
    · exact ⟨1,by simp [r]⟩
    exact h i
  obtain ⟨s,hs,k,hk⟩ := Links.common r hr hp
  have hD : s*k none=1 := (mul_comm _ _).trans (hk none).2.symm
  have hsmall : s ≤ 1 := hD ▸ le_mul_of_one_le_right hs.le (Nat.one_le_cast.mpr (hk none).1)
  let U : Mesh (Fin n) := ⟨s,k none,hs,hsmall,hD,k ∘ some,fun i => (hk (some i)).1,
    Links.Action.inner up ∘ E.endAt,up⟩
  exact ⟨U,rfl,fun _ => rfl,fun i => (mul_comm _ _).trans (hk (some i)).2.symm⟩

theorem Assigned.wave (A : Assigned E up U) (h : Admissible e C v) (i : Leg)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (a : Amps n) :
    slow E up v a (clock v (piece C v i) (side up t)) =
      fun j => a j * U.wave (q v) (Q v) (walk C v up i t) j := by
  funext j
  unfold slow Mesh.wave walk power Links.Action.weights
  rw [A.left,A.rates,side_cast,(h.along i).height (Links.Action.side_time up ht)]
  cases Links.Action.inner up (E.endAt j) <;>
    simp only [anchor,Interior.rate,Scene.ratio,Transfer.Sector.power,Bool.false_eq_true,
      ↓reduceIte,Complex.ofReal_neg,← Complex.exp_sub] <;> congr 2 <;> ring

end Hilbert16.Interior.Contour
