module

public import Hilbert16.Interior.TwoClock

@[expose] public section

/-! # Complete linear rate and slope margins in the physical cone -/

namespace Hilbert16.Interior.TwoClock

open Dulac Set Filter Function
open scoped Topology

noncomputable section

variable {m n : ℕ}

structure Cone (m n : ℕ) where
  slow : Rates m
  fast : Rates n
  minimum : Fin n → ℝ
  positive : ∀ i, 0 < minimum i
  low : ℝ
  high : ℝ
  nonneg : 0 ≤ low

namespace Cone

variable (D : Cone m n)

def envelope : Profile n := ⟨D.fast.left,D.minimum,D.positive⟩

def slopes (t : ℝ) : Prop :=
  D.low < t ∧ t < D.high ∧ (∀ i, 0 < D.slow.α i+D.slow.β i*t) ∧
    ∀ i, D.minimum i < D.fast.α i+D.fast.β i*t

def closed (p : Plane) : Prop :=
  0 ≤ p.1 ∧ D.low*p.1 ≤ p.2 ∧ p.2 ≤ D.high*p.1 ∧ (∀ i, 0 ≤ D.slow.speed p i) ∧
    ∀ i, D.minimum i*p.1 ≤ D.fast.speed p i

def region : Domain Plane :=
  let O := Domain.whole.restrict (fun p : Plane => p.1) (fun _ _ => analyticAt_fst)
  let O := O.restrict (fun p => p.2-D.low*p.1) (fun _ _ => analyticAt_snd.sub (analyticAt_const.mul analyticAt_fst))
  let O := O.restrict (fun p => D.high*p.1-p.2) (fun _ _ => (analyticAt_const.mul analyticAt_fst).sub analyticAt_snd)
  let A := Domain.all fun i => Domain.whole.restrict (fun p : Plane => D.slow.speed p i)
    (fun x _ => D.slow.analytic_speed x i)
  let B := Domain.all fun i => Domain.whole.restrict (fun p : Plane => D.fast.speed p i-D.minimum i*p.1)
    (fun x _ => (D.fast.analytic_speed x i).sub (analyticAt_const.mul analyticAt_fst))
  both O (both A B)

theorem mem_region (p : Plane) : p ∈ D.region.U ↔
    0 < p.1 ∧ D.low*p.1 < p.2 ∧ p.2 < D.high*p.1 ∧ (∀ i, 0 < D.slow.speed p i) ∧
      ∀ i, D.minimum i*p.1 < D.fast.speed p i := by
  unfold region
  simp only [mem_both,Domain.mem_all,Domain.whole,Domain.restrict,mem_inter_iff,mem_preimage,mem_Ioi,
    mem_univ,true_and,sub_pos,and_assoc]

theorem corner {p : Plane} (h : p ∈ D.region.U) : D.closed p := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := (D.mem_region _).mp h
  exact ⟨h₁.le,h₂.le,h₃.le,fun i => (h₄ i).le,fun i => (h₅ i).le⟩

theorem on_graph {t L : ℝ} (hL : 0 < L) (ht : D.slopes t) : (L,t*L) ∈ D.region.U := by
  refine (D.mem_region _).mpr ⟨hL,mul_lt_mul_of_pos_right ht.1 hL,
    mul_lt_mul_of_pos_right ht.2.1 hL,fun i => ?_,fun i => ?_⟩
  · simpa [Rates.speed,add_mul,mul_assoc] using mul_pos (ht.2.2.1 i) hL
  simpa [Rates.speed,add_mul,mul_assoc] using mul_lt_mul_of_pos_right (ht.2.2.2 i) hL

/-- Construction 12.22. For slow pure-state profiles no
positive lower bound independent of slope is imposed. -/
theorem small_slope {t : ℝ} (ht : D.low < t) (hu : t < D.high)
    (hs : ∀ i, D.slow.α i = 0 ∧ 0 < D.slow.β i)
    (hf : ∀ i, 2*D.minimum i ≤ D.fast.α i ∧ |D.fast.β i| * D.high ≤ D.fast.α i/4) : D.slopes t := by
  have hp := D.nonneg.trans_lt ht
  refine ⟨ht,hu,fun i => ?_,fun i => ?_⟩
  · rw [(hs i).1,zero_add]
    exact mul_pos (hs i).2 hp
  have h₁ := mul_le_mul_of_nonneg_left hu.le (abs_nonneg (D.fast.β i))
  have h₂ := mul_le_mul_of_nonneg_right (neg_le_abs (D.fast.β i)) hp.le
  linarith [(hf i).1,(hf i).2,D.positive i]

end Cone
end
end Hilbert16.Interior.TwoClock
