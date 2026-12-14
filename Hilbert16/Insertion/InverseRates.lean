module

public import Hilbert16.Insertion.PowerRates

@[expose] public section

/-! The reciprocal of a positive visible weight costs a single
fixed power even after arbitrarily many derivatives. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Implicit Reexpansion
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ι : Type*} {l : Filter ι} {x : ι → V} {U : ι → ℝ} {f g : V → ℝ} {k : ℕ} {a b : ℝ}

theorem inverse_charge {ε : ℝ} (hu : Tendsto U l atTop) (he : 0 ≤ ε) (hb : -ε ≤ b)
    (hn : ∀ᶠ i in l, f (x i) ≠ 0) (hf : JetRate l U x 0 k 0 f)
    (hv : Rate l U b (f⁻¹ ∘ x)) : JetRate l U x ε k b f⁻¹ := by
  induction k with
  | zero => exact hv
  | succ k ih =>
    have hp := (Reexpansion.power hu (ih hf.lower) 2).neg hu
    have hh := hp.bilin (hf.2.2.charge he) hu (ContinuousLinearMap.lsmul ℝ ℝ)
    refine JetRate.construct hv ?_ (hh.weaken (by norm_num; linarith))
    filter_upwards [hf.2.1,hn] with i hi hn
    filter_upwards [hi,hi.self_of_nhds.continuousAt.tendsto.eventually_ne hn] with z hd hz
    change HasFDerivAt (fun t => (f t)⁻¹) (-((f z)⁻¹^2) • fderiv ℝ f z) z
    rw [inv_pow]
    exact (hasDerivAt_inv hz).comp_hasFDerivAt z hd.hasFDerivAt

theorem inverse_roots (hu : Tendsto U l atTop) (hn : ∀ᶠ i in l, f (x i) ≠ 0)
    (hr : Rate l U a (f⁻¹ ∘ x))
    (hv : ∀ n : ℕ, 0 < n → ∃ g : V → ℝ, g^n = f ∧ JetRate l U x 0 k 0 g) :
    JetRate l U x 0 k a f⁻¹ := by
  apply JetRate.discharge
  intro ε he
  obtain ⟨n,hh⟩ := exists_nat_gt (max (-a / ε) 0)
  have hp : 0 < (n:ℝ) := (le_max_right _ _).trans_lt hh
  have hp' : 0 < n := by exact_mod_cast hp
  obtain ⟨g,hg,ht⟩ := hv n hp'
  have hi : ∀ᶠ i in l, g (x i) ≠ 0 := hn.mono fun i h hz => h (by rw [← hg,Pi.pow_apply,hz,zero_pow hp'.ne'])
  rw [← hg,← inv_pow] at hr ⊢
  have ha : -ε ≤ a / n := (le_div_iff₀ hp).mpr (by
    linarith [(div_lt_iff₀ he).mp ((le_max_left _ _).trans_lt hh)])
  have hd := inverse_charge hu he.le ha hi ht (root_rate (v := g⁻¹ ∘ x) hp' hr)
  simpa only [mul_div_cancel₀ _ hp.ne'] using Reexpansion.power hu hd n

variable {α : Type} {D : System α} {y : Y D.f} {p : ι → Space D.f} {u : Space D.f → ℝ}
theorem System.Roots.inverse_rate (h : D.Roots u) (hu : Tendsto U l atTop)
    (hx : Tendsto p l (D.box.drift ×ˢ 𝓝 y)) (hr : Rate l U a (u⁻¹ ∘ p)) :
    JetRate l U p 0 k a u⁻¹ := by
  apply inverse_roots hu (Eventually.of_forall fun i => (h.pos _).ne') hr
  intro n hn
  obtain ⟨g,hg,hb⟩ := h n hn
  exact ⟨g,funext (fun z => (hg z).2),(hb y).rate hx hu⟩

end Hilbert16.Insertion
