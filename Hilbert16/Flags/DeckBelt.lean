module

public import Hilbert16.Flags.DeckDepth
public import Hilbert16.Flags.DeckNesting
public import Hilbert16.Flags.BeltDecay

@[expose] public section

/-! The derivatives of the cutoff cost a fixed power of the
height. Junction decay absorbs that power. -/

noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}

namespace Deck
variable {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {A p ε δ : ℝ} {d k : ℕ} {i : Fin (n+1)}
local notation "Ω" => late m B
local notation "P" => D.sample bg B
variable [l.NeBot] {M:ℝ}
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (h : D.Draft bg B y d) (u : D.Rows bg B A p d)
  (h' : D.Draft bg (B+1) y d) (u' : D.Rows bg (B+1) A (p+1) d)
  (hM : L.Fixed M) (hA : M ≤ A) (hp : 2 ≤ p) (hd : p+4 ≤ (d:ℝ)) (hk : p ≤ (k:ℝ))
local notation "X" => D.sample bg B
local notation "Y" => D.sample bg (B+1)
local notation "b" => TargetFamily.background X
local notation "a" => TargetFamily.anchor X
local notation "z" => TargetFamily.place X
local notation "σ" => (D.row (Fin.last n))
local notation "χ" => D.gates bg ε
local notation "e" => D.active bg B i A p
local notation "F" => (fun x : β × ℂ => D.seed (Prod.fst x))
variable (j : ι)
local notation "g" => component D.seed j
local notation "W" => (fun t => component (D.row t) j)
local notation "G" => (fun x : β × ℂ => W i (Prod.fst x) - g (Prod.fst x))
local notation "E" => D.echo bg B
local notation "sub" => (fun δ => (tendsto_id.mono_left TargetFamily.part_le : Tendsto id (e δ) Ω))

variable (hj : i ≠ 0)
local notation "𝒪" => (D.overlap bg B i A p)
local notation "τ" => (fun i => W i ∘ Prod.fst)
local notation "Q" => TargetFamily.depthCost X i

local notation "r" => (radius k (β:=β))
local notation "ℬ" => TargetFamily.belt X i
local notation "C₀" => (fun ε x => mixture (D.gates bg ε (Prod.fst x) i) (τ i x) (τ (prev i) x))
variable (hd' : p+5 ≤ (d:ℝ))
omit [l.NeBot] in
lemma less_defect (u : ℂ→ℂ) (t : ℂ) : defectSize 1 u t ≤ defectSize 2 u t :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => norm_nonneg _)

include hg hs h h' u' hM hA hp hk hj hd'

theorem Draft.overlap_disc : ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ η : ℝ,0 < η → ∃ s > (0:ℝ),∀ᶠ x in 𝒪 δ,
    η ≤ (X).depthTilt i x → ∀ t,dist t x.2 ≤ r x →
      DiscEstimate.DiscData 2 (τ i x - τ (prev i) x) t (2*Real.exp (-s*Q x)) := by
  have hu := u'.overlap_data hg hs h' hM hA (by linarith : 2 ≤ p+1) (by linarith : p+1+4 ≤ (d:ℝ)) j hj
  obtain ⟨ε,hε,hu⟩ := ((TestPath.small_parameters one_pos).and hu).exists
  filter_upwards [TestPath.small_parameters (half_pos hε.1)] with δ hδ η hη
  let R := surround (𝒪 δ) Prod.snd r
  have h₀ : R ≤ surround (e δ) Prod.snd r := surround.mono_base inf_le_left
  have hW : R ≤ halo m B k := h₀.trans (surround.mono_base TargetFamily.part_le)
  have hh := h.nest hg hs h' (by linarith [hM.large] : 0 ≤ A) hp hk hδ.1.le (hδ.2.trans_lt (half_lt_self hε.1))
  have ht : Tendsto projectDisc R ((Y).overlap A (p+1) i ε) :=
    le_inf ((hh i).mono_left h₀) ((hh (prev i)).mono_left (surround.mono_base inf_le_right))
  have hC := h.carry hg hs h' (k:=k) (half_pos hη).le (half_lt_self hη) i
  have hD := h.cost (k:=k) (A:=A) (p:=p) (i:=i) (δ:=δ) hg hs h'
  obtain ⟨s,hs,hu⟩ := hu (η/2) (half_pos hη)
  refine ⟨s/4,by positivity,?_⟩
  filter_upwards [surround.every.mp (ht.eventually hu),surround.every.mp (hC.filter_mono hW),surround.every.mp (hD.filter_mono h₀),
    TargetFamily.part_here.filter_mono (show 𝒪 δ ≤ e δ from inf_le_left)] with x hu hc hd hx hη t ht
  have hc := (hc t ht ⟨hx.1.1,hη⟩).2
  refine (hu t ht hc).weaken (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  have hdepth := mul_le_mul_of_nonneg_left (hd t ht) hs.le
  linarith

include u
theorem Draft.belt_decay : ∀ᶠ ε in 𝓝[>] (0:ℝ),∃ s > (0:ℝ),∀ᶠ x in ℬ ε,
    defectSize 1 (C₀ ε x) (z x) ≤ Real.exp (-s*Q x) := by
  have hd : p+4 ≤ (d:ℝ) := by linarith
  obtain ⟨S⟩ := h.sampling.attains hg hs
  filter_upwards [ArcCenters.taper_width.eventually (h.overlap_disc hg hs h' u' hM hA hp hk j hj hd'),
    ArcCenters.taper_width.eventually (u.child_depth hg hs h hM hA hp hd j hj),
    ArcCenters.taper_width.eventually (u.regular (prev i)),
    TestPath.small_parameters (by norm_num : 0 < (1:ℝ)/5)] with ε hD hC hS he
  obtain ⟨t,ht,hD⟩ := hD (ε/4) (div_pos he.1 (by norm_num))
  obtain ⟨U,hu,hC⟩ := hC
  let s := min (t/4) (U/2)
  have hpos : 0 < s := lt_min (by positivity) (by positivity)
  have ht' : s ≤ t/4 := min_le_left _ _
  have hu' : s ≤ U/2 := min_le_right _ _
  refine ⟨s,hpos,?_⟩
  have hB := TargetFamily.belt_prop («P»:=X) (i:=i) (h.tapers hg hs u hM hA hp he)
  have h₀ : ℬ ε ≤ Ω := TargetFamily.belt_le
  have h₁ : ℬ ε ≤ 𝒪 (5*ε) := le_inf (le_inf h₀ (le_principal_iff.mpr (hB.mono fun _ h => h.1)))
    (le_inf h₀ (le_principal_iff.mpr (hB.mono fun _ h => h.2.1 hj)))
  let R := S.reindex (tendsto_id.mono_left h₀)
  have hw : ∀ᶠ x in ℬ ε,|((X).place x).im| * (X).speed i x ≤ 2 := hB.mono fun _ h => h.1.1.1.2.1
  have hcap := R.depth_cap (i:=i) hw (k+3) 2 ht
  filter_upwards [hB,hcap,hD.filter_mono h₁,hC.filter_mono h₁,hS.filter_mono (h₁.trans inf_le_right),
    h.gate_cap hg hs u hM hA hp (i:=i) he,
    R.depth_absorb (i:=i) hw 16 9 hpos,R.depth_absorb (i:=i) hw 2 0 hpos,
    (R.depth_grows (i:=i) hw).eventually_gt_atTop 0] with x hB hcap hD hC hS hG hF h₂ hd
  have hH := hB.2.2.2.1
  have hV : ((X).place x).im = x.2.im := rfl
  have hF : 16/|x.2.im|^9 ≤ Real.exp (s*Q x) := hV ▸ hF hH
  have h₂ : 2 ≤ Real.exp (s*Q x) := by
    have hu := h₂ hH
    rw [pow_zero,div_one] at hu
    exact hu
  have hcap : JetCap 2 (τ i x-τ (prev i) x) (z x) (Real.exp (-(t/2)*Q x)) := hcap hH _ (fun w hw =>
    hD hB.2.2.1.1 w hw)
  have hdecay (q : ℝ) (hq : 2*s ≤ q) : Real.exp (s*Q x)*Real.exp (-q*Q x) ≤ Real.exp (-s*Q x) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    change 0 < Q x at hd
    nlinarith only [mul_le_mul_of_nonneg_right hq hd.le]
  have hu := (mul_le_mul_of_nonneg_right h₂ (Real.exp_pos (-U*Q x)).le).trans (hdecay U (by linarith))
  have ht := (mul_le_mul_of_nonneg_right hF (Real.exp_pos (-(t/2)*Q x)).le).trans (hdecay (t/2) (by linarith))
  have hC := (less_defect _ _).trans hC
  have hS : ContDiffAt ℝ 2 (τ (prev i) x) (z x) := (contDiffAt_pi.mp hS.1 j).of_le (by norm_num)
  rw [defectSize_one] at hC ⊢
  refine (hG.mix_defect hcap hS).trans ?_
  change _+8*(|x.2.im|^9)⁻¹*Real.exp (-(t/2)*Q x) ≤ _
  rw [div_eq_mul_inv] at ht
  linarith

end Deck
end Hilbert16.Flags.Layout


