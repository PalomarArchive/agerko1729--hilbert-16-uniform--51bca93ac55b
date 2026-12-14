module

public import Hilbert16.Flags.Intrinsic.ImplicitJet

@[expose] public section

/-! Vanishing horizontal jets pass through an implicit scalar
solve. Mixed jets are taken on paths where the trial value is
held fixed at its sampled value. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.ImplicitJet
variable {α : Type} (l : Filter α) (z : α → ℂ) (u : α → ℂ → ℂ) (f : α → V → ℂ)

structure Slow : Prop where
  analytic : ∀ᶠ x in l,AnalyticAt ℂ (f x) (z x,u x (z x))
  bound : ∀ j,∃ C,∀ᶠ x in l,‖mix (f x) 0 j (z x,u x (z x))‖ ≤ C
  vanishes : ∀ k j,0 < k → Tendsto (fun x => mix (f x) k j (z x,u x (z x))) l (𝓝 0)

def mixed (n k j : ℕ) (x : α) := iteratedDeriv n (read (mix (f x) k j) (u x)) (z x)

def speed (n : ℕ) (x : α) := iteratedDeriv n (u x) (z x)

def Stops (n : ℕ) := ∀ k,0 < k → k ≤ n → Tendsto (speed z u k) l (𝓝 0)

variable {l z u f} (h : Slow l z u f) (hu : ∀ᶠ x in l,AnalyticAt ℂ (u x) (z x))
local notation "m" => mixed z u f
local notation "v" => speed z u
include h

lemma Slow.stationary (k j : ℕ) : ∃ C,∀ᶠ x in l,‖m 0 k j x‖ ≤ C := by
  simp only [mixed,iteratedDeriv_zero,read]
  rcases k.eq_zero_or_pos with rfl|hk
  · exact h.bound j
  exact ⟨1,((h.vanishes k j hk).norm.eventually_le_const (by simp))⟩

include hu
lemma Slow.linear {n : ℕ} (hs : Stops l z u n)
    (hr : ∀ s ≤ n,∀ k j,0 < s+k → Tendsto (m s k j) l (𝓝 0)) (k j : ℕ) :
    Tendsto (fun x => m (n+1) k j x - v (n+1) x * m 0 k (j+1) x) l (𝓝 0) := by
  let q := fun a x => (n.choose a : ℂ)*v (a+1) x * m (n-a) k (j+1) x
  have ht : Tendsto (fun x => ∑ a ∈ Finset.range n,q a x) l (𝓝 0) := by
    have hp (a) (ha : a ∈ Finset.range n) : Tendsto (q a) l (𝓝 0) := by
      have hn := Finset.mem_range.mp ha
      have h₁ := (hs (a+1) (by omega) (by omega)).const_mul (n.choose a:ℂ)
      have h₂ := hr (n-a) (by omega) k (j+1) (by omega)
      simpa only [mul_zero] using h₁.mul h₂
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum _ hp
  have hp := (hr n le_rfl (k+1) j (by omega)).add ht
  rw [add_zero] at hp
  refine hp.congr' ?_
  filter_upwards [h.analytic,hu] with x ha hu
  simp only [mixed,speed,q,step ha hu k j n,Finset.sum_range_succ,Nat.choose_self,Nat.cast_one,one_mul,Nat.sub_self]
  ring

theorem Slow.transport {n : ℕ} (hs : Stops l z u n) :
    ∀ s ≤ n,∀ k j,0 < s+k → Tendsto (m s k j) l (𝓝 0) := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro hs' k j hk
    cases s with
    | zero =>
      change Tendsto (fun x => iteratedDeriv 0 _ _) l _
      simpa only [iteratedDeriv_zero,read] using h.vanishes k j (by omega)
    | succ t =>
      have he := h.linear hu (n:=t) (fun a ha ht => hs a ha (by omega))
        (fun a ha => ih a (by omega) (by omega)) k j
      have hp := (hs (t+1) (by omega) hs').zero_mul_isBoundedUnder_le (h.stationary k (j+1))
      simpa only [sub_add_cancel,zero_add] using he.add hp

theorem Slow.implicit {c : ℂ} (hc : c ≠ 0)
    (hd : Tendsto (fun x => dy (f x) (z x,u x (z x))) l (𝓝 c))
    (he : ∀ᶠ x in l,read (f x) (u x) =ᶠ[𝓝 (z x)] 0) :
    ∀ n,Stops l z u n := by
  have hd' : Tendsto (m 0 0 1) l (𝓝 c) := by
    change Tendsto (fun x => iteratedDeriv 0 (read (dy (f x)) (u x)) (z x)) l _
    simpa only [iteratedDeriv_zero,read] using hd
  intro n
  induction n with
  | zero => intro k hk ht;omega
  | succ n ih =>
    intro k hk ht
    rcases ht.eq_or_lt with rfl|ht
    swap; exact ih k hk (by omega)
    have hlin := (h.linear hu ih (h.transport hu ih) 0 0).neg.div hd' hc
    rw [neg_zero,zero_div] at hlin
    refine hlin.congr' ?_
    filter_upwards [he,hd'.eventually (eventually_ne_nhds hc)] with x hx hd
    have hz : m (n+1) 0 0 x = 0 := by
      change iteratedDeriv (n+1) (read (f x) (u x)) (z x) = 0
      rw [hx.iteratedDeriv_eq]
      simp
    simp [hz,hd]

end Hilbert16.Flags.ImplicitJet
