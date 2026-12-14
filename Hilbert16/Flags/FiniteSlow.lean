module

public import Hilbert16.Flags.Intrinsic.ImplicitLimit

@[expose] public section

/-! Finite-order implicit transport. A derivative of order N uses
only mixed derivatives of total order at most N. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.ImplicitJet
variable {α : Type} (l : Filter α) (z : α → ℂ) (u : α → ℂ → ℂ) (f : α → V → ℂ)

structure SlowThrough (N : ℕ) : Prop where
  analytic : ∀ᶠ x in l,AnalyticAt ℂ (f x) (z x,u x (z x))
  bound : ∀ j ≤ N,∃ C,∀ᶠ x in l,‖mix (f x) 0 j (z x,u x (z x))‖ ≤ C
  vanishes : ∀ k j,0 < k → k+j ≤ N → Tendsto (fun x => mix (f x) k j (z x,u x (z x))) l (𝓝 0)

variable {l z u f} {N : ℕ} (h : SlowThrough l z u f N) (hu : ∀ᶠ x in l,AnalyticAt ℂ (u x) (z x))
local notation "m" => mixed z u f
local notation "v" => speed z u
include h

lemma SlowThrough.stationary {k j : ℕ} (hN : k+j ≤ N) : ∃ C,∀ᶠ x in l,‖m 0 k j x‖ ≤ C := by
  simp only [mixed,iteratedDeriv_zero,read]
  rcases k.eq_zero_or_pos with rfl|hk
  · exact h.bound j (by omega)
  exact ⟨1,((h.vanishes k j hk hN).norm.eventually_le_const (by simp))⟩

include hu
lemma SlowThrough.linear {n : ℕ} (hs : Stops l z u n)
    (hr : ∀ s ≤ n,∀ k j,0 < s+k → s+k+j ≤ N → Tendsto (m s k j) l (𝓝 0)) (k j : ℕ) (hN : n+1+k+j ≤ N) :
    Tendsto (fun x => m (n+1) k j x - v (n+1) x * m 0 k (j+1) x) l (𝓝 0) := by
  let q := fun a x => (n.choose a : ℂ)*v (a+1) x * m (n-a) k (j+1) x
  have ht : Tendsto (fun x => ∑ a ∈ Finset.range n,q a x) l (𝓝 0) := by
    have hp (a) (ha : a ∈ Finset.range n) : Tendsto (q a) l (𝓝 0) := by
      have hn := Finset.mem_range.mp ha
      have h₁ := (hs (a+1) (by omega) (by omega)).const_mul (n.choose a:ℂ)
      have h₂ := hr (n-a) (by omega) k (j+1) (by omega) (by omega)
      simpa only [mul_zero] using h₁.mul h₂
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum _ hp
  have hp := (hr n le_rfl (k+1) j (by omega) (by omega)).add ht
  rw [add_zero] at hp
  refine hp.congr' ?_
  filter_upwards [h.analytic,hu] with x ha hu
  simp only [mixed,speed,q,step ha hu k j n,Finset.sum_range_succ,Nat.choose_self,Nat.cast_one,one_mul,Nat.sub_self]
  ring

theorem SlowThrough.transport {n : ℕ} (hs : Stops l z u n) :
    ∀ s ≤ n,∀ k j,0 < s+k → s+k+j ≤ N → Tendsto (m s k j) l (𝓝 0) := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro hs' k j hk hN
    cases s with
    | zero =>
      change Tendsto (fun x => iteratedDeriv 0 _ _) l _
      simpa only [iteratedDeriv_zero,read] using h.vanishes k j (by omega) (by omega)
    | succ t =>
      have he := h.linear hu (n:=t) (fun a ha ht => hs a ha (by omega))
        (fun a ha => ih a (by omega) (by omega)) k j hN
      have hp := (hs (t+1) (by omega) hs').zero_mul_isBoundedUnder_le (h.stationary (k:=k) (j:=j+1) (by omega))
      simpa only [sub_add_cancel,zero_add] using he.add hp

theorem SlowThrough.implicit {c : ℂ} (hc : c ≠ 0)
    (hd : Tendsto (fun x => dy (f x) (z x,u x (z x))) l (𝓝 c))
    (he : ∀ᶠ x in l,read (f x) (u x) =ᶠ[𝓝 (z x)] 0) :
    ∀ n ≤ N,Stops l z u n := by
  have hd' : Tendsto (m 0 0 1) l (𝓝 c) := by
    change Tendsto (fun x => iteratedDeriv 0 (read (dy (f x)) (u x)) (z x)) l _
    simpa only [iteratedDeriv_zero,read] using hd
  intro n
  induction n with
  | zero => intro _ k hk ht;omega
  | succ n ih =>
    intro hN
    specialize ih (by omega)
    intro k hk ht
    rcases ht.eq_or_lt with rfl|ht
    swap; exact ih k hk (by omega)
    have hlin := (h.linear hu ih (h.transport hu ih) 0 0 (by omega)).neg.div hd' hc
    rw [neg_zero,zero_div] at hlin
    refine hlin.congr' ?_
    filter_upwards [he,hd'.eventually (eventually_ne_nhds hc)] with x hx hd
    have hz : m (n+1) 0 0 x = 0 := by
      change iteratedDeriv (n+1) (read (f x) (u x)) (z x) = 0
      rw [hx.iteratedDeriv_eq]
      simp
    simp [hz,hd]

end Hilbert16.Flags.ImplicitJet

