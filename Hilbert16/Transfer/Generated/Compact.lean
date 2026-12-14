module

public import Hilbert16.Flags.JetExpansion
public import Hilbert16.Transfer.Generated.Stack

@[expose] public section

/-! Uniform expansion for ordinary coordinates in a compact
set, including tests with moving backgrounds. -/

noncomputable section
namespace Hilbert16.Flags.Generated
open Filter Topology Set
variable {α X Y : Type*} [TopologicalSpace X] {l : Filter α} {K : Set X} {ord : α → X}

lemma eventually_compact {p : α → Prop} (hk : IsCompact K) (ho : ∀ᶠ x in l, ord x ∈ K)
    (h : ∀ m ≤ l, ∀ y ∈ K, Tendsto ord m (𝓝 y) → ∀ᶠ x in m, p x) : ∀ᶠ x in l, p x := by
  refine mem_iff_ultrafilter.mpr fun u hu => ?_
  obtain ⟨y,hy,ht⟩ := hk.ultrafilter_le_nhds' (u.map ord) (ho.filter_mono hu)
  exact h u hu y hy ht

lemma tendsto_compact {F : α → Y} {g : Filter Y}
    (hk : IsCompact K) (ho : ∀ᶠ x in l, ord x ∈ K)
    (h : ∀ m ≤ l, ∀ y ∈ K, Tendsto ord m (𝓝 y) → Tendsto F m g) : Tendsto F l g :=
  fun s hs => eventually_compact (p := fun x => F x ∈ s) hk ho fun m hm y hy ht => h m hm y hy ht hs

variable {E P I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype I] [Fintype P]
  {n : ℕ} {F : P → Space E I ℂ → ℂ} {J : Set E} {t : α → E}
  (A : Generators (n+1) P I) (χ : Character (n+1) α ℂ)

theorem Generators.transition_compact (hχ : ∀ a, 0 < a → Tendsto (χ (.ofAdd a)) l (𝓝 0))
    (hf : ∀ y ∈ J, ∀ p, AnalyticAt ℂ (F p) (y,0)) (hk : IsCompact J) (ho : ∀ᶠ x in l, t x ∈ J)
    (r : ℝ) (e : Exponent (n+1)) (he : Exponent.head e ≤ r) :
    Tendsto (fun x => χ (.ofAdd (-e)) x * (A.read χ F (t x) x - A.truncate χ F r (t x) x)) l (𝓝 0) :=
  tendsto_compact hk ho fun _ hm _ hy ht => A.transition χ (fun a ha => (hχ a ha).mono_left hm)
    (hf _ hy) ht r e he

lemma bounded_compact {g : Space E I ℂ → ℂ} {u : α → I → ℂ} (hg : ∀ y ∈ J, AnalyticAt ℂ g (y,0))
    (hk : IsCompact J) (ho : ∀ᶠ x in l, t x ∈ J) (hu : Tendsto u l (𝓝 0)) :
    ∃ C : ℝ, ∀ᶠ x in l, ‖g (t x,u x)‖ ≤ C ∧ AnalyticAt ℂ g (t x,u x) := by
  have hc : ContinuousOn (fun y => ‖g (y,0)‖) J :=
    fun y hy => (((hg y hy).continuousAt.comp (f := fun y => (y,0)) (continuousAt_id.prodMk continuousAt_const)).norm).continuousWithinAt
  obtain ⟨C,hC⟩ := (hk.image_of_continuousOn hc).bddAbove
  refine ⟨C+1,eventually_compact hk ho fun _ hm y hy ht => ?_⟩
  have hp := ht.prodMk_nhds (hu.mono_left hm)
  have hl := ((hg y hy).continuousAt.tendsto.comp hp).norm
  have h' := hC (mem_image_of_mem _ hy)
  exact (hl.eventually (eventually_le_nhds (h'.trans_lt (lt_add_one _)))).and
    (hp.eventually (hg _ hy).eventually_analyticAt)

end Hilbert16.Flags.Generated

