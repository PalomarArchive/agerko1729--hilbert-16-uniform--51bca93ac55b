module

public import Hilbert16.Interior.JetThresholds

@[expose] public section

/-!
# Excluding a second retention (§12.14, Steps 4–5)

After the retaining branch has an absolute bound, Cauchy's
estimate also bounds its next Taylor coefficient. The next
cutoff is chosen once for the entire finite exponent list.
-/

noncomputable section
open Set Metric Filter
open scoped Topology
namespace Hilbert16.Interior.Scalar

def coeff (i : ℕ) (f : ℂ → ℂ) (z : ℂ) := iteratedDeriv i f z / i.factorial

theorem coeff_cauchy {r M : ℝ} (hr : 0 < r) {z : ℂ} {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall z r)) (h : ∀ y ∈ sphere z r, ‖f y‖ ≤ M) (i : ℕ) :
    ‖coeff i f z‖ ≤ M/r^i := by
  have hs : DiffContOnCl ℂ f (ball z r) :=
    ⟨hf.differentiableOn.mono ball_subset_closedBall,hf.continuousOn.mono closure_ball_subset_closedBall⟩
  have ht := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le i hr hs h
  rw [coeff,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity : (0:ℝ) < i.factorial)]
  simpa only [mul_div_assoc,mul_comm (M/r^i)] using ht

def inner (i : ℕ) (h : ℂ) (f : ℂ → ℂ) (z s : ℂ) := h*coeff i f z*s^(i-1)

theorem retention_cutoff (i : ℕ) (hi : 2 ≤ i) (G : Finset ℂ) {B r K M : ℝ}
    (hB : 0 < B) (hr : 0 < r) (hM : 0 ≤ M) :
    ∀ᶠ δ in 𝓝 (0:ℝ), ∀ γ ∈ G, ∀ (h : ℂ) (f : ℂ → ℂ) (z s : ℂ),
      ‖h‖ ≤ 2 → ‖s‖ ≤ K*δ → AnalyticOnNhd ℂ f (closedBall z r) → (∀ y ∈ sphere z r, ‖f y‖ ≤ M) →
      inner i h f z s ≠ 0 → γ = 0 ∨ B < ‖γ / inner i h f z s‖ := by
  let g := fun δ => B*(2*(M/r^i)*(K*δ)^(i-1))
  have hg : ContinuousAt g 0 := by unfold g; fun_prop
  have h₀ : g 0 = 0 := by simp [g,zero_pow (by omega : i-1 ≠ 0)]
  apply (eventually_all_finset G).mpr
  intro γ _
  by_cases hn : γ = 0
  · exact Eventually.of_forall fun _ _ _ _ _ _ _ _ _ _ => Or.inl hn
  have hp : g 0 < ‖γ‖ := h₀.symm ▸ norm_pos_iff.mpr hn
  filter_upwards [hg.eventually_lt continuousAt_const hp] with δ hd h f z s hh hs hf hu hl
  right
  rw [norm_div,lt_div_iff₀ (norm_pos_iff.mpr hl)]
  refine lt_of_le_of_lt ?_ hd
  have hb := coeff_cauchy hr hf hu i
  simp only [inner,norm_mul,norm_pow,g]
  gcongr

theorem finite_tree {α : Type} (edge : α → α → Prop) (order : α → ℕ) (canRetain : α → Bool)
    (hf : ∀ a, {x | edge a x}.Finite)
    (h : ∀ a b, edge a b → order b < order a ∨
      (order b = order a ∧ canRetain a = true ∧ canRetain b = false)) (a : α) :
    {x | Relation.ReflTransGen edge a x}.Finite := by
  let N := fun b => 2 * order b + if canRetain b then 1 else 0
  have hd (a b) (he : edge a b) : N b < N a := by
    rcases h a b he with h|⟨h,ha,hb⟩
    · unfold N
      split_ifs <;> omega
    simp [N,h,ha,hb]
  have H (n : ℕ) : ∀ a, N a < n → {x | Relation.ReflTransGen edge a x}.Finite := by
    induction n with
    | zero => exact fun _ hn => (Nat.not_lt_zero _ hn).elim
    | succ n ih =>
      intro a hn
      let s := {x | edge a x}
      let t := fun b => {x | Relation.ReflTransGen edge b x}
      have ht (b) (hb : b ∈ s) : (t b).Finite := ih _ ((hd _ _ hb).trans_le (Nat.lt_succ_iff.mp hn))
      refine ((finite_singleton a).union ((hf a).biUnion ht)).subset ?_
      intro x hx
      rcases Relation.ReflTransGen.cases_head hx with he|⟨b,hb,hx⟩
      · exact Or.inl he.symm
      exact Or.inr (mem_iUnion₂.mpr ⟨b,hb,hx⟩)
  exact H _ _ (Nat.lt_succ_self _)

end Hilbert16.Interior.Scalar
