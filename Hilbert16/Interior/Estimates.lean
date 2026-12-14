module

public import Hilbert16.Interior.Model

@[expose] public section

/-! # Uniform real solvability on an unbounded layer clock (§13.2) -/

namespace Hilbert16.Interior.Model

open Dulac Filter Set Function
open scoped Topology

noncomputable section

variable {P : Type} {n : ℕ} (M : Model P n) {K : Set P} {ρ r : ℝ}

def cost (a : Args P n) (hL : 0 ≤ a.2.2 0) (C : ℝ) (hC : 0 ≤ C) : Cost :=
  ((Cost.const (C*|a.2.2 1|) (mul_nonneg hC (abs_nonneg _))).add
    ((layerCost M.endAt M.lam _ M.pos hL).mul (C*|a.2.2 2|) (mul_nonneg hC (abs_nonneg _)))).add
      ((M.profiles.cost a.2.1 hL).mul (C*|a.2.2 3|) (mul_nonneg hC (abs_nonneg _)))

def mass (a : Args P n) :=
  |a.2.2 1| + |a.2.2 2| * min (a.2.2 0) (1/M.lam) + |a.2.2 3| * M.profiles.mass a.2.1

theorem cost_bound (a : Args P n) (hL : 0 ≤ a.2.2 0) (C : ℝ) (hC : 0 ≤ C) :
    (M.cost a hL C hC).primitive 1 ≤ C * M.mass a := by
  simp only [cost,Cost.const,Cost.add,Cost.mul,mul_one,mass,mul_add,← mul_assoc]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (layer_bound ..)
    (mul_nonneg hC (abs_nonneg _))))
    (mul_le_mul_of_nonneg_left (M.profiles.cost_bound _ _) (mul_nonneg hC (abs_nonneg _)))

variable {C : ℝ} {a : Args P n}

theorem forcing (hC : 0 ≤ C) (hb : M.Bounded K ρ r C)
    (hi : Input K ρ a) {t z : ℝ} (ht : t ∈ Time) (hz : |z| ≤ r) :
    |M.field (a,t,z) + (a.2.2 4*M.damp (M.tensor a (t,z)))*z| ≤
      (M.cost a hi.2.2.1 C hC).rate t := by
  let k := a.2.2
  let v := M.tensor a (t,z)
  let X := k 1 * M.base v
  let Y := k 0 * k 2 * v.2.2.1 * M.gain v
  let Z := k 0 * k 3 * (M.diff v - M.diff (reset v))
  have hv : v ∈ working K ρ r := M.tensor_mem hi ⟨ht,abs_le.mp hz⟩
  obtain ⟨h₁,h₂,h₃⟩ := hb v hv
  have hL : 0 ≤ k 0 := hi.2.2.1
  have he : 0 ≤ v.2.2.1 := hv.2.2.1.1
  have hx : |X| ≤ C*|k 1| := by
    rw [show |X| = |M.base v| * |k 1| by unfold X; rw [abs_mul,mul_comm]]
    exact mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)
  have hy : |Y| ≤ C*|k 2| * (k 0*v.2.2.1) := by
    calc
      |Y| = (k 0*|k 2| * v.2.2.1)*|M.gain v| := by
        simp only [Y,abs_mul,abs_of_nonneg hL,abs_of_nonneg he]
      _ ≤ (k 0*|k 2| * v.2.2.1)*C :=
        mul_le_mul_of_nonneg_left h₂ (mul_nonneg (mul_nonneg hL (abs_nonneg _)) he)
      _ = _ := by ring
  have hz' : |Z| ≤ C*|k 3| * (M.profiles.cost a.2.1 hi.2.2.1).rate t := by
    calc
      |Z| = k 0*|k 3| * |M.diff v - M.diff (reset v)| := by
        simp only [Z,abs_mul,abs_of_nonneg hL]
      _ ≤ k 0*|k 3| * (C*‖v.2.1‖) := mul_le_mul_of_nonneg_left h₃ (mul_nonneg hL (abs_nonneg _))
      _ = C*|k 3| * (k 0*‖v.2.1‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (M.profiles.cost_controls _ _ _) (mul_nonneg hC (abs_nonneg _))
  change |-(k 4 * M.damp v)*z + X + Y + Z + (k 4*M.damp v)*z| ≤ _
  rw [show -(k 4 * M.damp v)*z + X + Y + Z + (k 4*M.damp v)*z = X+Y+Z by ring]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hx hy)) hz')

variable [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem majorizes (h : M.Regular K ρ r) (hC : 0 ≤ C) (hb : M.Bounded K ρ r C)
    (hi : Input K ρ a) :
    Majorizes (fun u => M.field (a,u)) r (M.cost a hi.2.2.1 C hC) (Cost.const 0 le_rfl) := by
  intro t ht s hs
  have hm (z : ℝ) (hz : |z| ≤ r) :
      0 ≤ (a.2.2 4*M.damp (M.tensor a (t,z)))*s :=
    mul_nonneg (mul_nonneg hi.2.2.2 (h.2.2.2.2 _ (M.tensor_mem hi ⟨ht,abs_le.mp hz⟩))) hs.1
  have hp : |s| ≤ r := by simpa [abs_of_nonneg hs.1] using hs.2
  have hn : |-s| ≤ r := by rwa [abs_neg]
  have h₁ := (abs_le.mp (M.forcing hC hb hi ht hp)).2
  have h₂ := (abs_le.mp (M.forcing hC hb hi ht hn)).1
  simp only [Cost.const,zero_mul,add_zero]
  constructor <;> linarith [hm s hp,hm (-s) hn]

theorem solve [CompleteSpace P] (hc : IsCompact K) (hr : 0 < r) (h : M.Regular K ρ r) :
    ∃ C > 0, ∀ (a : Args P n) (u : ℝ), Input K ρ a → |u|+C*M.mass a < r →
      (a,u) ∈ valid M.field ∧ (∀ t ∈ Time, |solution M.field (a,u) t| < r) ∧
        AnalyticAt ℝ (endpoint M.field) (a,u) := by
  obtain ⟨C,hC,hb⟩ := M.bound hc h
  refine ⟨C,hC,fun a u hi hs => ?_⟩
  have hs' : (|u|+(M.cost a hi.2.2.1 C hC.le).primitive 1) *
      Real.exp ((Cost.const 0 le_rfl).primitive 1) < r := by
    simp only [Cost.const,zero_mul,Real.exp_zero,mul_one]
    exact (add_le_add le_rfl (M.cost_bound a hi.2.2.1 C hC.le)).trans_lt hs
  obtain ⟨h₁,h₂⟩ := controlled (p := (a,u)) hr (fun _ hv => M.analytic_field h hi hv)
    (M.majorizes h hC.le hb hi) hs'
  exact ⟨h₁,h₂,analytic_endpoint h₁⟩

end
end Hilbert16.Interior.Model
