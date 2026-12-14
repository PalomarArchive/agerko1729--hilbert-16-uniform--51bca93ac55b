module

public import Hilbert16.Flags.DeckCharge
public import Hilbert16.Flags.EchoDepth

@[expose] public section

/-! On an angular junction, errors on either side have a
common exponential bound in the depth of the provisional row. -/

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

include hg hs h u hM hA hp hd
theorem Rows.echo_depth : ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ u : ℝ,0 < u → ∀ᶠ x in e δ,
    0 < Q x ∧ Q x/2 ≤ (E i).depthCost i x ∧
    (u ≤ (X).depthTilt i x → u/4*Q x ≤ height i ((E i).point x)) := by
  obtain ⟨S⟩ := h.sampling.attains hg hs
  filter_upwards [u.echo_cost hg hs h hM hA hp hd (i:=i)] with δ h u hu
  have ht := (S.grows i).mono_left (show e δ ≤ Ω from TargetFamily.part_le)
  have hh := TargetFamily.shifted_depth ht h.2.2.2.2 h.2.2.2.1 (half_pos hu)
  filter_upwards [hh,h.2.2.2.2,ht.eventually_gt_atTop 0] with x hx he ht
  refine ⟨hx.1,hx.2.1,fun hb => ?_⟩
  have hp : u/2 ≤ (E i).depthTilt i x := by linarith [(abs_le.mp hx.2.2.2).1]
  have hr : 0 < (E i).speed i x := he.symm ▸ ht
  rw [TargetFamily.depth_height _ _ _ hr.ne']
  calc
    _ = (Q x/2)*(u/2) := by ring
    _ ≤ _ := mul_le_mul hx.2.1 hp (half_pos hu).le ((half_pos hx.1).le.trans hx.2.1)

include hj
theorem Rows.child_depth : ∀ᶠ δ in 𝓝[>] (0:ℝ),∃ t > (0:ℝ),∀ᶠ x in 𝒪 δ,
    defectSize 2 (τ (prev i) x) (z x) ≤ Real.exp (-t*Q x) := by
  filter_upwards [u.echo_depth hg hs h hM hA hp hd (i:=i),
    u.lower_charge hg hs h hM hA hp hd j hj] with δ h hc
  obtain ⟨t,ht,hc⟩ := hc
  refine ⟨t/2,half_pos ht,?_⟩
  filter_upwards [hc,(h 1 one_pos).filter_mono (show 𝒪 δ ≤ e δ from inf_le_left)] with x hc hh
  exact hc.trans (Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hh.2.1 ht.le]))

theorem Rows.overlap_data : ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ u : ℝ,0 < u → ∃ k > (0:ℝ),∀ᶠ x in 𝒪 δ,
    u ≤ (X).depthTilt i x → DiscEstimate.DiscData 2 (τ i x-τ (prev i) x) (z x) (2*Real.exp (-k*Q x)) := by
  filter_upwards [u.gap i hj,u.echo_same (i:=i),u.echo_cost hg hs h hM hA hp hd (i:=i),
    u.echo_damping hg hs h hM hA hp hd j (i:=i),
    u.regular i,
    u.regular (prev i),
    u.child_depth hg hs h hM hA hp hd j hj,
    u.echo_depth hg hs h hM hA hp hd (i:=i)] with δ hgap hsame hc he hp hj hs hd u hu
  obtain ⟨t,ht,C,hh⟩ := hgap
  have ht' := half_pos ht
  obtain ⟨s,hs,hS⟩ := hs
  let k := min (t/2*(u/4)) s
  refine ⟨k,lt_min (by positivity) hs,?_⟩
  have h₁ : 𝒪 δ ≤ e δ := inf_le_left
  have h₂ : 𝒪 δ ≤ (X).part A p (prev i) δ := inf_le_right
  have hgap : Expansion.Estimate (𝒪 δ) (height i ∘ (E i).point)
      (fun x => τ i x (z x)-τ (prev i) x (z x)) t := by
    refine ⟨C,?_⟩
    filter_upwards [hh,hsame.filter_mono h₁] with x hx he
    simp only [comp_apply,he.2]
    exact (norm_le_pi_norm (D.row i x.1 x.2-D.row (prev i) x.1 x.2) j).trans hx
  filter_upwards [hgap.absorb ((hc.1.large i le_rfl).mono_left h₁) (half_lt_self ht),
    (hd u hu).filter_mono h₁,(he.2 (t/2) ht'.le).filter_mono h₁,hS,
    hp.filter_mono h₁,hj.filter_mono h₂] with x hgap hd hp hj h₁ h₂ hx
  have hmain : Real.exp (-(t/2)*height i ((E i).point x)) ≤ Real.exp (-k*Q x) := by
    rw [Real.exp_le_exp,neg_mul,neg_mul,neg_le_neg_iff]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hd.1.le).trans
      ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left (hd.2.2 hx) ht'.le))
  have hnext : Real.exp (-s*Q x) ≤ Real.exp (-k*Q x) := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) hd.1.le)
  rw [two_mul]
  refine DiscEstimate.difference (contDiffAt_pi.mp h₁.1 j) (contDiffAt_pi.mp h₂.1 j) ((hgap.trans hmain).trans (le_add_of_nonneg_right (Real.exp_pos _).le)) ?_
  exact fun j hj' => add_le_add ((defectSize_le hj').trans (hp.trans hmain)) ((defectSize_le hj').trans (hj.trans hnext))

end Deck
end Hilbert16.Flags.Layout


