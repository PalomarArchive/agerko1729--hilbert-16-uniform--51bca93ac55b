module

public import Hilbert16.Flags.DampedJets
public import Hilbert16.Flags.TrialJets
public import Hilbert16.Flags.RowResponse
public import Hilbert16.Flags.Freezing.Fixed

@[expose] public section

/-! Derivative and defect bounds at receding
transverse samples of an intermediate row. -/

noncomputable section
open Function Filter Set Topology Complex Asymptotics
open scoped ComplexConjugate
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

lemma TargetJets.active_height {δ : ℝ} (hd : δ ∈ Ioc (0:ℝ) 1) (hi : i < Fin.last n) :
    ∀ᶠ x in P.part A p i δ,(P.place x).im ≠ 0 := by
  rcases m.eq_or_neBot with hm|hm
  · simp [part,hm]
  obtain ⟨_,U,_⟩ := h.fixedTest ht hg hs hM hA univ_mem 0 hp
  have he := (U.part i hd).mono_right (U.family.active_annulus i 0 hd)
  filter_upwards [he.eventually (U.family.here 0 (U.family.annulus i))] with x hx hv
  have hb := hx.1.2 _ hi
  change 1/4 ≤ |(P.place x).im| * _ at hb
  rw [hv,abs_zero,zero_mul] at hb
  linarith

variable (hf : L.RowFreezes bg y A i F S) (w : ι → ℂ)
  {z : β → Point n (ι → ℂ)} {t : β → ℂ} (hz : ∀ᶠ x in m,P.point x = L.trialPoint bg w (z x) (t x))
  (ht' : Tendsto t m (𝓝 0))
local notation "H" => L.trialField bg w F
local notation "D" => (fun x => jetNorm (dbar (H (z x))) (t x))

include hf hz ht' in
theorem TargetJets.trial_chart : ∀ᶠ δ in 𝓝[>] (0:ℝ),∃ r > 0,
    (∀ᶠ x in P.part A p i δ,ContDiffAt ℝ 2 (H (z x)) (t x) ∧ L.JetDamped i (P.point x) r (D x)) ∧
      Tendsto D (P.part A p i δ) (𝓝 0) := by
  filter_upwards [hf P h ht hp,TestPath.small_parameters one_pos] with δ hf he
  obtain ⟨r,hr,K,hf⟩ := hf 2
  let e := P.part A p i δ
  let V := expense i ∘ P.point
  let q := fun x => L.trialPoint bg w (z x)
  have h₁ : L.CostControl e i P.point := fun r hr K => h.compensated_cost ht hg hs hM hA hp he hr i K
  obtain ⟨hu,hv⟩ := h.part_sizes ht hg hs hM hA hp he i
  have hu : Tendsto V e atTop := tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) hu
  have hz' : ∀ᶠ x in e,P.point x = q x (t x) := hz.filter_mono part_le
  have hh : ∀ j ≤ i, ExpBound e V (fun x => (q x (t x)).1 j) := by
    intro j hj
    refine ⟨1+1/A,?_⟩
    filter_upwards [hv j hj,hz'] with x hx hz
    rw [← hz];exact hx
  have h₂ : Tendsto (fun x => (q x (t x)).2) e (𝓝 (lift y)) :=
    ((ht.target_limit.congr' h.target).mono_left part_le).congr' (hz'.mono fun _ h => congrArg Prod.snd h)
  obtain ⟨h₃,h₄⟩ := L.trial_jets bg w 2 hu (ht'.mono_left part_le) h₂ hg hh
  have hb : ∀ᶠ x in e,∀ᶠ s in 𝓝 (t x), L.Balanced bg (q x s) :=
    .of_forall fun _ => .of_forall fun _ => L.rebuild_balanced bg _
  exact ⟨_,half_pos hr,h₁.composition hr hz' hb hu hf h₃ h₄⟩

end Hilbert16.Flags.Layout.TargetFamily

