module

public import Hilbert16.Flags.Variations.BorderMoves

@[expose] public section

/-! The displacement of the ordinary variables need not
have a fixed direction. Rebuild the dependent slots after
changing each coordinate. -/

noncomputable section
open Filter Function Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response TrialSegment Spectrum Implicit
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {side : Bool} {y : ι→ℝ}
local notation "Y" => (ι→ℂ)
local notation "X" => Point n (ι→ℂ)
local notation "ℬ" => L.sampleBorder y bg i side
variable [l.NeBot] (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))

attribute [local irreducible] sampleBorder
open scoped Classical

lemma rate_reheight {E : Type} [NormedAddCommGroup E] {U V : β → ℝ} {a : ℝ} {t : β → E}
    (hu : Tendsto U m atTop) (hd : Tendsto (fun x => V x-U x) m (𝓝 0))
    (ht : Rate m U a t) : Rate m V a t := by
  intro b hb
  obtain ⟨c,hc,hc'⟩ := exists_between hb
  have hh := hd.const_mul b
  rw [mul_zero] at hh
  filter_upwards [ht c hc',(hu.const_mul_atTop (sub_pos.mpr hc)).eventually_ge_atTop 1,
    hh.eventually_le_const one_pos] with x hx hu hv
  exact hx.trans (Real.exp_le_exp.mpr (by linarith only [hu,hv]))

omit [l.NeBot] in
lemma trial_rebuild (w : X) (b v : Y) (t : ℂ) :
    L.trialPoint bg v (L.rebuild bg (w.1,b)) t = L.rebuild bg (w.1,b+t • v) := by
  unfold trialPoint
  refine (L.rebuild_balanced _ _).unique (L.rebuild_balanced _ _) rfl ?_
  intro j hj
  simp [rebuild,L.regenerated_free bg hj]

include hg hs
theorem sample_move {w : β → X} (hw : Tendsto w m ℬ) {v : β → Y} {a : ℝ} (ha : 0 < a)
    (hv : Rate m (height i ∘ w) a v) :
    let z := fun x => L.rebuild bg ((w x).1,(w x).2+v x)
    Tendsto z m ℬ ∧ ∀ j ≤ i,Tendsto (fun x => coord j (z x)-coord j (w x)) m (𝓝 0) := by
  let Z := fun (s:Finset ι) (x:β) => L.rebuild bg ((w x).1,(w x).2+∑ k ∈ s,Pi.single k (v x k))
  have hh (s:Finset ι) : Tendsto (Z s) m ℬ ∧ ∀ j ≤ i,Tendsto (fun x => coord j (Z s x)-coord j (w x)) m (𝓝 0) := by
    induction s using Finset.induction with
    | empty =>
      have he : w =ᶠ[m] Z ∅ := by
        filter_upwards [hw.eventually sample_balanced] with x hx
        simp only [Z,Finset.sum_empty,add_zero,Prod.mk.eta,hx.fixed]
      refine ⟨hw.congr' he,fun _ _ => tendsto_const_nhds.congr' ?_⟩
      filter_upwards [he] with x hx;rw [hx,sub_self]
    | @insert k s hk ih =>
      have hv' := hv.of_le (g:=fun x => v x k) (.of_forall fun x => norm_le_pi_norm (v x) k)
      have hu := ((sample_overlap hg hs).pull hw).large i le_rfl
      have ht := continuous_re.continuousAt.tendsto.comp (ih.2 i le_rfl)
      have ht' : Rate m (height i ∘ Z s) a (fun x => v x k) := rate_reheight hu ht hv'
      have h₂ := sample_step hg hs ih.1 (Pi.single k 1) ha ht'
      have he (x) : L.trialPoint bg (Pi.single k 1) (Z s x) (v x k) = Z (insert k s) x := by
        simp only [Z,trial_rebuild,← Pi.single_smul,smul_eq_mul,mul_one,Finset.sum_insert hk]
        rw [add_assoc,add_comm (∑ j ∈ s,Pi.single j (v x j))]
      simp only [he] at h₂
      refine ⟨h₂.1,fun j hj => ?_⟩
      simpa only [sub_add_sub_cancel,zero_add] using (h₂.2 j hj).add (ih.2 j hj)
  simpa only [Z,Finset.univ_sum_single] using hh Finset.univ

theorem sample_displacement {w z : β → X} (hw : Tendsto w m ℬ) {a : ℝ} (ha : 0 < a)
    (hv : Rate m (height i ∘ w) a (fun x => (z x).2-(w x).2))
    (he : ∀ᶠ x in m,L.Balanced bg (z x) ∧ ∀ j,¬ L.dep j → (w x).1 j=(z x).1 j) :
    Tendsto z m ℬ ∧ ∀ j ≤ i,Tendsto (fun x => coord j (z x)-coord j (w x)) m (𝓝 0) := by
  let u := fun x => L.rebuild bg ((w x).1,(w x).2+((z x).2-(w x).2))
  have hh : u =ᶠ[m] z := by
    filter_upwards [he] with x hx
    dsimp only [u];rw [add_sub_cancel]
    exact (L.rebuild_balanced _ _).unique hx.1 rfl (fun j hj => (L.regenerated_free bg hj _).trans (hx.2 j hj))
  obtain ⟨h₁,h₂⟩ := sample_move hg hs hw ha hv
  exact ⟨h₁.congr' hh,fun j hj => (h₂ j hj).congr' (hh.mono fun x h =>
    congrArg (fun t => coord j t-coord j (w x)) h)⟩

end Hilbert16.Flags.Layout
