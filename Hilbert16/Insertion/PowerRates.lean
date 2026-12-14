module

public import Hilbert16.Insertion.WidthShift

@[expose] public section

/-! Arbitrarily high bounded roots preserve the full decay rate
of a scalar through every mixed derivative. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Implicit Reexpansion
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ι : Type*} {l : Filter ι} {x : ι → V} {U : ι → ℝ} {f g : V → ℝ} {k : ℕ} {a b : ℝ}

theorem root_rate {v : ι → ℝ} {n : ℕ} (hn : 0 < n) (hr : Rate l U a (fun i => v i ^ n)) :
    Rate l U (a/n) v := by
  intro d hd
  filter_upwards [hr (d*n) ((lt_div_iff₀ (by exact_mod_cast hn)).mp hd)] with i hi
  rw [norm_pow,show -(d*n)*U i = ↑n*(-d*U i) by ring,Real.exp_nat_mul] at hi
  exact le_of_not_gt (fun h => (not_lt_of_ge hi) (pow_lt_pow_left₀ h (Real.exp_pos _).le hn.ne'))

theorem many_roots (hu : Tendsto U l atTop) (hr : Rate l U a (f ∘ x))
    (hv : ∀ n : ℕ, 0 < n → ∃ g : V → ℝ, g^n = f ∧ JetRate l U x 0 k 0 g) :
    JetRate l U x 0 k a f := by
  apply JetRate.discharge
  intro ε he
  obtain ⟨n,hn⟩ := exists_nat_gt (max (a / ε) 0)
  have hn' : 0 < (n:ℝ) := (le_max_right _ _).trans_lt hn
  obtain ⟨g,hg,ht⟩ := hv n (by exact_mod_cast hn')
  rw [← hg] at hr ⊢
  have ha : a / n ≤ ε := (div_le_iff₀ hn').mpr (by
    rw [mul_comm]; exact ((div_lt_iff₀ he).mp ((le_max_left _ _).trans_lt hn)).le)
  have hd := Reexpansion.charge ht (root_rate (v := g ∘ x) (by exact_mod_cast hn') hr) he.le (sub_nonpos.mpr ha)
  simpa only [mul_div_cancel₀ _ hn'.ne'] using Reexpansion.power hu hd n

variable {α : Type} {D : System α} {y : Y D.f} {p : ι → Space D.f} {u : Space D.f → ℝ}
theorem System.Roots.rate (h : D.Roots u) (hu : Tendsto U l atTop)
    (hx : Tendsto p l (D.box.drift ×ˢ 𝓝 y)) (hr : Rate l U a (u ∘ p)) :
    JetRate l U p 0 k a u := by
  apply many_roots hu hr
  intro n hn
  obtain ⟨g,hg,hb⟩ := h n hn
  exact ⟨g,funext (fun z => (hg z).2),(hb y).rate hx hu⟩

end Hilbert16.Insertion
