module

public import Hilbert16.Elimination.Taylor

@[expose] public section

/-!
# Limits on rescaled centres (Lemma 8.8)

The index may include a moving point in the state box. The
hypothesis on order-m jets concerns every point between that
state and the derivative centre.
-/

noncomputable section
open Filter Set Topology
namespace Hilbert16.Elimination

variable {X : Type*} {l : Filter X} {m : ℕ}

theorem value_tendsto {g u : X → ℝ} {b : X → ℕ → ℝ} {G U : ℝ} {c : ℕ → ℝ}
    (hg : Tendsto g l (𝓝 G)) (hu : Tendsto u l (𝓝 U))
    (hb : ∀ j < m-1, Tendsto (fun x => b x j) l (𝓝 (c j))) :
    Tendsto (fun x => value m (g x) (b x) (u x)) l (𝓝 (value m G c U)) :=
  ((hg.mul (hu.pow _)).div_const _).add (tendsto_finsetSum _ fun j hj =>
    (((hb j (Finset.mem_range.mp hj)).mul (hu.pow _)).div_const _))

/-- The derivative centre of a family along the sequence. -/
structure Centre (l : Filter X) (m : ℕ) where
  hm : 2 ≤ m
  f : X → ℝ → ℝ
  z : X → ℝ
  y : X → ℝ
  analytic : ∀ᶠ x in l, AnalyticOnNhd ℝ (f x) (uIcc (z x) (y x))
  centre : ∀ᶠ x in l, jet (f x) (z x) (m-1) = 0
  g : ℝ
  hg : g ≠ 0
  uniform : ∀ p : X → ℝ, (∀ᶠ x in l, p x ∈ uIcc (z x) (y x)) →
    Tendsto (fun x => jet (f x) (p x) m) l (𝓝 g)

namespace Centre
variable (D : Centre l m)

def c (x : X) : ℕ → ℝ := jet (D.f x) (D.z x)

def w (x : X) : ℝ := jet (D.f x) (D.y x) (m-1)

def field (x : X) : ℝ := D.f x (D.y x)

def H (x : X) : ℝ := mass m (D.c x)

/-- Exact Taylor formula in w. The displacement is w/a where a
has the same nonzero limit as the leading Taylor derivative b. -/
theorem expand :
    ∃ a b : X → ℝ, Tendsto a l (𝓝 D.g) ∧ Tendsto b l (𝓝 D.g) ∧
      (∀ᶠ x in l, D.field x = value m (b x) (D.c x) (D.w x / a x)) := by
  classical
  let S := fun x => uIcc (D.z x) (D.y x)
  have he : ∀ x : X, ∃ p q : ℝ, AnalyticOnNhd ℝ (D.f x) (S x) →
      jet (D.f x) (D.z x) (m-1) = 0 →
      p ∈ S x ∧ q ∈ S x ∧ D.w x = jet (D.f x) p m * (D.y x - D.z x) ∧
      D.field x = value m (jet (D.f x) q m) (D.c x) (D.y x - D.z x) := by
    intro x
    by_cases h : AnalyticOnNhd ℝ (D.f x) (S x) ∧ jet (D.f x) (D.z x) (m-1) = 0
    · obtain ⟨p,hp,q,hq,he⟩ := taylor_center D.hm h.1 h.2
      exact ⟨p,q,fun _ _ => ⟨hp,hq,he⟩⟩
    exact ⟨0,0,fun u v => (h ⟨u,v⟩).elim⟩
  choose p q hpq using he
  have h := (D.analytic.and D.centre).mono fun x hx => hpq x hx.1 hx.2
  let a := fun x => jet (D.f x) (p x) m
  let b := fun x => jet (D.f x) (q x) m
  have ha := D.uniform p (h.mono fun _ he => he.1)
  refine ⟨a,b,ha,D.uniform q (h.mono fun _ he => he.2.1),?_⟩
  filter_upwards [ha.eventually_ne D.hg,h] with x hx he
  rw [he.2.2.1,mul_div_cancel_left₀ _ hx]
  exact he.2.2.2

/-- Convergence at any fixed or convergent sequence of normalized
states. The width can have either sign. -/
theorem rescale {s : X → ℝ} {c : ℕ → ℝ} {u : ℝ}
    (hc : ∀ j < m-1, Tendsto (fun x => quotients m (D.c x) (s x) j) l (𝓝 (c j)))
    (hu : Tendsto (fun x => D.w x / s x) l (𝓝 u)) :
    Tendsto (fun x => D.field x / s x ^ m) l (𝓝 ((leading m D.g c).eval u)) := by
  obtain ⟨a,b,ha,hb,he⟩ := D.expand
  rw [leading_eval]
  refine (value_tendsto hb (hu.div ha D.hg) hc).congr' ?_
  filter_upwards [he] with x hx
  rw [hx,value_rescale,div_right_comm]
  rfl

/-- A nonzero coefficient survives. The resulting analytic germ
has strictly smaller order at all new base points. -/
theorem drop [l.NeBot] {s : X → ℝ} {c : ℕ → ℝ} {κ : ℝ}
    (hc : ∀ j < m-1, Tendsto (fun x => quotients m (D.c x) (s x) j) l (𝓝 (c j)))
    (hk : 0 < κ) (hH : ∀ᶠ x in l, κ ≤ D.H x / s x ^ (2*m.factorial)) (u : ℝ) :
    analyticOrderAt (fun t => (leading m D.g c).eval t) u < (m : ℕ∞) :=
  leading_order D.hg (survives hc hk hH) u

end Centre

/-- Stability under the two errors at a re-expanded chart. -/
theorem reexpand {s t f g : X → ℝ} {c : ℝ}
    (hs : ∀ᶠ x in l, s x ≠ 0) (hr : Tendsto (fun x => t x / s x) l (𝓝 1))
    (he : Tendsto (fun x => (g x - f x) / s x^m) l (𝓝 0))
    (hf : Tendsto (fun x => f x / s x^m) l (𝓝 c)) :
    Tendsto (fun x => g x / t x^m) l (𝓝 c) := by
  have h := (he.add hf).div (hr.pow m) (pow_ne_zero _ one_ne_zero)
  simp only [zero_add,one_pow,div_one] at h
  refine h.congr' ?_
  filter_upwards [hs,hr.eventually_ne one_ne_zero] with x hx htx
  have ht : t x ≠ 0 := fun he => htx (by simp [he])
  dsimp
  rw [div_pow]
  field_simp
  ring

end Hilbert16.Elimination
