module

public import Hilbert16.Flags.ActiveScales

@[expose] public section

/-! Estimates at actual displacement samples obtained
by selection from the full trial discs. -/

noncomputable section
open Function Filter Set Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags

variable {β γ X E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]
  {m : Filter β} {l : Filter γ} {b : γ → β} {V : β → ℝ} {W : γ → ℝ} {x : β → X} {N : ℕ}

lemma ExpJets.select {f : β → X → E} (h : ExpJets m V N f x) (hb : Tendsto b l m)
    (hw : V ∘ b =ᶠ[l] W) : ExpJets l W N (f ∘ b) (x ∘ b) := by
  refine ⟨hb.eventually h.regular,fun k hk => ?_⟩
  obtain ⟨C,h⟩ := h.size k hk
  exact ⟨C,((hb.eventually h).and hw).mono fun _ h => by rw [← h.2];exact h.1⟩

namespace Layout
open Transfer
variable {α ι : Type} [Fintype ι] {u : Filter α} {f : Frame α} {n : ℕ}

structure Exposure (L : Layout f u n) (m : Filter β) (bg : Fin (n+1) → (ι → ℂ) → ℂ) (y : ι → ℂ)
    (i : Fin (n+1)) (F : Point n (ι → ℂ) → ℂ) (S : RowFormula n (ι → ℂ))
    (a : β → α) (t : β → ℂ) (z : β → Point n (ι → ℂ)) (N : ℕ) : Prop where
  site : L.FreezeSite m bg i F S z t N
  ordinary : Tendsto (fun x => (z x).2) m (𝓝 y)
  free : ∀ᶠ x in m,∀ j ≤ i,¬L.dep j → AnalyticAt ℂ (L.path (a x) (fun _ _ => 0) j) (t x)
  scale : ∀ j ≤ i,ExpBound m (overhead i z t) (fun x => (z x).1 j)
  jets : ∀ j ≤ i,¬L.dep j → ExpJets m (overhead i z t) N
    (fun x => Complex.exp ∘ L.path (a x) (fun _ _ => 0) j) t

variable {L : Layout f u n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℂ}
    {i : Fin (n+1)} {F : Point n (ι → ℂ) → ℂ} {S : RowFormula n (ι → ℂ)}
    {a : β → α} {t : β → ℂ} {z : β → Point n (ι → ℂ)} {w : γ → Point n (ι → ℂ)}

lemma Exposure.select (h : L.Exposure m bg y i F S a t z N) (hb : Tendsto b l m)
    (he : z ∘ b =ᶠ[l] w) : L.Exposure l bg y i F S (a ∘ b) (t ∘ b) w N := by
  have ht : (overhead i z t) ∘ b =ᶠ[l] overhead i w (t ∘ b) := by
    filter_upwards [he] with x hx
    simp only [comp_apply,overhead,← hx]
  have hv := (h.site.large.comp hb).congr' (he.fun_comp (expense i))
  refine ⟨⟨hv,?_,?_⟩,(h.ordinary.comp hb).congr' (he.fun_comp Prod.snd),hb.eventually h.free,?_,
    fun j hj hf => (h.jets j hj hf).select hb ht⟩
  · intro r hr K
    filter_upwards [hb.eventually (h.site.costs r hr K),he] with x hx he
    rw [← he];exact hx
  · obtain ⟨r,hr,K,hf⟩ := h.site.samples
    refine ⟨r,hr,K,?_⟩
    filter_upwards [hb.eventually hf,he] with x hx he
    rw [← he];exact hx
  intro j hj
  obtain ⟨C,hc⟩ := h.scale j hj
  refine ⟨C,?_⟩
  filter_upwards [hb.eventually hc,he,ht] with x hx he ht
  rw [← ht,← he];exact hx

end Layout
end Hilbert16.Flags

namespace Hilbert16.Flags.Layout.TargetFamily
open Complexify Transfer CauchyGreen
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {A B C M p : ℝ} {P : L.TargetFamily m B (Y := ι → ℂ)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
  {Q : β → Gaussian.Request ι d} {i : Fin (n+1)}
  {S : RowFormula n (ι → ℂ)} {F : Point n (ι → ℂ) → ℂ}
  [l.NeBot] (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  (hM : L.Fixed M) (hA : M ≤ A) (hp : 2 ≤ p)
include h ht hg hs hM hA hp

theorem TargetJets.exposure (hf : L.RowFreezes bg y A i F S) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ N,L.Exposure (P.part A p i δ) bg (lift y) i F S P.anchor P.place P.point N := by
  filter_upwards [TestPath.small_parameters one_pos,hf P h ht hp] with δ hd hf N
  obtain ⟨hu,hv⟩ := h.part_sizes ht hg hs hM hA hp hd i
  have h₀ : 0 < A := by linarith [hM.large]
  refine ⟨⟨tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) hu,
      fun _ hr K => h.priced_cost ht hg hs hM hA hp hd hr i K,hf N⟩,
    (ht.target_limit.congr' h.target).mono_left part_le,h.active_free ht hg hs hM hA hp hd,?_,
    fun _ hj hf => h.active_scales ht hg hs hM hA hp hd hj hf N⟩
  intro j hj
  refine ⟨1+1/A,(hv j hj).mono fun x hx => hx.trans (Real.exp_le_exp.mpr ?_)⟩
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (costHeight_nonneg i (P.place x))) (by positivity)

end Hilbert16.Flags.Layout.TargetFamily

