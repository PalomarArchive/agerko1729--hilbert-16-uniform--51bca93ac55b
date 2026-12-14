module

public import Hilbert16.Interior.SceneTiny

@[expose] public section

/-! # A rate cone near a limiting slope, including small slopes -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene.Affine
open TwoClock

variable {m n : ℕ}

def rates (r β : Fin n → ℚ) (σ l : ℝ) : Rates n where
  left i := decide ((r i:ℝ)+(β i:ℝ)*σ*l < 0)
  α i := rate (decide ((r i:ℝ)+(β i:ℝ)*σ*l < 0)) (r i)
  β i := rate (decide ((r i:ℝ)+(β i:ℝ)*σ*l < 0)) ((β i:ℝ)*σ)

theorem physical (r β : Fin n → ℚ) (σ l : ℝ) (a : Amplitudes n) (k t : ℝ) (i : Fin n) :
    (rates r β σ l).physical a k t i = a i*Real.exp (((r i:ℝ)+(β i:ℝ)*σ*k)*t) := by
  by_cases h : (r i:ℝ)+(β i:ℝ)*σ*l < 0 <;> simp [Rates.physical,rates,wave,rate,h,add_comm]

theorem at_limit (r β : Fin n → ℚ) (σ l : ℝ) (i) :
    (rates r β σ l).α i + (rates r β σ l).β i*l = |(r i:ℝ)+(β i:ℝ)*σ*l| := by
  by_cases h : (r i:ℝ)+(β i:ℝ)*σ*l < 0
  · simp [rates,rate,h,abs_of_neg h]; ring
  simp [rates,rate,h,abs_of_nonneg (le_of_not_gt h)]

variable (u : Fin m → ℚ) (r β : Fin n → ℚ) (σ l : ℝ)
  (hr : ∀ i, (r i:ℝ)+(β i:ℝ)*σ*l ≠ 0)

def cone : Cone m n where
  slow := rates 0 u σ 1
  fast := rates r β σ l
  minimum i := |(r i:ℝ)+(β i:ℝ)*σ*l|/2
  positive i := half_pos (abs_pos.mpr (hr i))
  low := 0
  high := l+1
  nonneg := le_rfl

theorem slow_rate (i : Fin m) (k : ℝ) :
    (rates 0 u σ 1).α i + (rates 0 u σ 1).β i*k = |(u i:ℝ)*σ| *k := by
  have h₀ : (rates 0 u σ 1).α i = 0 := by simp [rates,rate]
  have h := at_limit 0 u σ 1 i
  simp only [Pi.zero_apply,Rat.cast_zero,h₀,zero_add,mul_one] at h
  rw [h₀,h,zero_add]

theorem neighborhood (hu : ∀ i, u i ≠ 0) (hs : σ ≠ 0) :
    ∀ᶠ k in 𝓝 l, 0 < k → (cone u r β σ l hr).slopes k := by
  let A := rates r β σ l
  have h (i) : ∀ᶠ k in 𝓝 l, |(r i:ℝ)+(β i:ℝ)*σ*l|/2 < A.α i + A.β i*k := by
    have hc : ContinuousAt (fun k => A.α i+A.β i*k) l := by fun_prop
    apply hc.tendsto.eventually_const_lt
    rw [at_limit]
    exact half_lt_self (abs_pos.mpr (hr i))
  filter_upwards [Iio_mem_nhds (lt_add_one l),eventually_all.mpr h] with k hk h hp
  refine ⟨hp,hk,fun i => ?_,h⟩
  change 0 < (rates 0 u σ 1).α i + (rates 0 u σ 1).β i*k
  rw [slow_rate]
  exact mul_pos (abs_pos.mpr (mul_ne_zero (by exact_mod_cast hu i) hs)) hp

end Hilbert16.Interior.Scene.Affine

