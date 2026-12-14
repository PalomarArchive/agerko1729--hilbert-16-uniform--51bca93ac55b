module

public import Hilbert16.Interior.SceneSimple
public import Hilbert16.Interior.SceneRatios

@[expose] public section

/-! # Real profiles with independent rational time and state weights -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Profiles Diagonal

variable {α ι Q : Type} [Fintype ι] {n : ℕ}

def joint (r β : Fin n → ℚ) (a : Space Q n) (s v : ℝ) : Space Q n :=
  (a.1,fun i => a.2 i * Real.exp ((r i:ℝ)*s+(β i:ℝ)*v))

structure Array2 (α ι : Type) where
  coeff : α → ι → ℂ
  a : ι → ℚ
  b : ι → ℚ

namespace Array2
variable (A : Array2 α ι)

def eval (c : α) (s v : ℝ) (i : ι) := A.coeff c i * ↑(Real.exp ((A.a i:ℝ)*s+(A.b i:ℝ)*v))

def fixed (c : α) (i : ι) := if A.a i = 0 ∧ A.b i = 0 then A.coeff c i else 0

def moving (c : α) (i : ι) := if A.a i = 0 ∧ A.b i = 0 then 0 else A.coeff c i

def weight (i : ι) := if A.a i = 0 ∧ A.b i = 0 then 1 else A.a i

def r (j : Fin (count ι)) := A.weight ((index ι).symm j).1
def β (j : Fin (count ι)) := A.b ((index ι).symm j).1

def pick (c : α) := (A.fixed c,Profiles.split (A.moving c))

theorem nontrivial (i) : A.r i ≠ 0 ∨ A.β i ≠ 0 := by
  unfold r β weight
  split
  · exact .inl one_ne_zero
  rename_i h
  exact not_and_or.mp h

def current (t v : Point α → ℝ) (x : Point α) := joint A.r A.β (A.pick x.1) (t x) (v x)

theorem physical (c : α) (s v : ℝ) :
    joint A.r A.β (A.pick c) s v = (A.fixed c,Profiles.split (A.eval c s v - A.fixed c)) := by
  refine Prod.ext rfl (funext fun i => ?_)
  let j := ((index ι).symm i).1
  have he : A.eval c s v j-A.fixed c j = A.moving c j*↑(Real.exp ((A.r i:ℝ)*s+(A.β i:ℝ)*v)) := by
    by_cases h : A.a j = 0 ∧ A.b j = 0
    · simp [eval,fixed,moving,h.1,h.2]
    simp only [eval,fixed,moving,ite_eq_right h,sub_zero]
    rw [show A.r i = A.a j from ite_eq_right h]; rfl
  simp only [joint,pick,Profiles.split,Pi.sub_apply]
  dsimp only [j] at he
  rw [he]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,ite_mul,mul_zero,zero_add,sub_zero]

theorem recover (t v : Point α → ℝ) (x : Point α) :
    join (A.current t v x) = A.eval x.1 (t x) (v x) := by
  rw [current,physical,join_split,add_sub_cancel]

theorem limit {U : Generic α} {t v : Point α → ℝ} {p : ι → ℂ}
    (he : ∀ i, Tendsto (fun x => A.eval x.1 (t x) (v x) i) U.tested (𝓝 (p i)))
    (hv : ∀ i, ¬ (A.a i = 0 ∧ A.b i = 0) → p i = 0) :
    Tendsto (A.current t v) U.tested (𝓝 (p,0)) := by
  have hf : Tendsto (fun x : Point α => A.fixed x.1) U.tested (𝓝 p) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    by_cases h : A.a i = 0 ∧ A.b i = 0
    · simpa [eval,fixed,h.1,h.2] using he i
    simp only [fixed,ite_eq_right h,hv i h]; exact tendsto_const_nhds
  have h := (tendsto_pi_nhds.mpr he).sub hf
  rw [sub_self] at h
  have hh := hf.prodMk_nhds (continuous_split.continuousAt.tendsto.comp h)
  rw [split_zero] at hh
  exact hh.congr' (.of_forall fun x => (A.physical x.1 (t x) (v x)).symm)

end Array2
end Hilbert16.Interior.Scene
