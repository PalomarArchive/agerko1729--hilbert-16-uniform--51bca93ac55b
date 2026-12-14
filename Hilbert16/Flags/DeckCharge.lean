module

public import Hilbert16.Flags.DeckSmooth
public import Hilbert16.Flags.OverlapCharge

@[expose] public section

/-! Control of all earlier compensated weights under a tiny
displacement of the vector of ordinary variables. -/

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

omit [l.NeBot] in
include hg in
lemma scene_tiny {q : Filter (β × ℂ)} {v w : β → ℂ → ι → ℂ}
    (ha : Tendsto (D.scene bg B v).ord q (𝓝 (lift y))) (hb : Tendsto (D.scene bg B w).ord q (𝓝 (lift y)))
    {t C : ℝ} (ht : 0 < t) (he : ∀ᶠ x in q,‖(D.scene bg B w).ord x - (D.scene bg B v).ord x‖ ≤
      Real.exp (C-t*height i ((D.scene bg B v).point x))) :
    (D.scene bg B v).TinyMove (D.scene bg B w) q i := by
  refine ⟨rfl,rfl,fun j hj _ => ?_⟩
  obtain ⟨K,J,hJ,hK⟩ := ((hg _ hj).contDiffAt (n:=1)).exists_lipschitzOnWith
  refine ⟨t,ht,(K:ℝ)+C,?_⟩
  filter_upwards [he,ha.eventually hJ,hb.eventually hJ] with x hx ha hb
  have hh := hK.dist_le_mul _ hb _ ha
  rw [dist_eq_norm,dist_eq_norm] at hh
  refine hh.trans ?_
  rw [add_sub_assoc,Real.exp_add]
  exact mul_le_mul ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) hx (norm_nonneg _) (Real.exp_pos _).le

omit [l.NeBot] in
include u hj in
lemma Rows.echo_gap : ∀ᶠ δ in 𝓝[>] (0:ℝ),∃ t>0,∃ C,∀ᶠ x in 𝒪 δ,
    ‖(E i).ord x - (E (prev i)).ord x‖ ≤ Real.exp (C-t*height i ((E i).point x)) := by
  filter_upwards [u.gap i hj,u.echo_same (i:=i),u.echo_same (i:=prev i)] with δ ht h₁ h₂
  obtain ⟨t,ht,C,h⟩ := ht
  refine ⟨t,ht,C,?_⟩
  filter_upwards [h,h₁.filter_mono (show 𝒪 δ ≤ e δ from inf_le_left),
    h₂.filter_mono (show 𝒪 δ ≤ (X).part A p (prev i) δ from inf_le_right)] with x hx h₁ h₂
  rwa [h₁.1,h₁.2,h₂.1]

include hg hs h u hM hA hp hd
lemma Rows.echo_damping : ∀ᶠ δ in 𝓝[>] (0:ℝ),
    (∃ t>0,∀ᶠ x in e δ,L.JetDamped i ((E i).point x) t (defectSize 2 (τ i x) (z x))) ∧
    ∀ C : ℝ,0 ≤ C → ∀ᶠ x in e δ,defectSize 2 (τ i x) (z x) ≤ Real.exp (-C*height i ((E i).point x)) := by
  filter_upwards [u.defect i j,u.priced hg hs h hM hA hp hd (i:=i),u.echo_same (i:=i)] with δ ht hK hY
  obtain ⟨t,ht,hh⟩ := ht
  refine ⟨⟨t,ht,?_⟩,fun C hC => ?_⟩
  · filter_upwards [hh,hY] with x hh he
    rw [he.2];exact hh
  filter_upwards [hh,hY,hK t ht C] with x hh he hK
  rw [he.2]
  refine (hh.exponential hK).trans (Real.exp_le_exp.mpr ?_)
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hC)
  change ((D.raw bg i x).1 i).re ≤ 1+((D.raw bg i x).1 i).re+costHeight i x.2
  have hcost : 0 ≤ costHeight i x.2 := by
    unfold costHeight
    split
    · exact le_rfl
    exact Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  linarith

include hj
lemma Rows.echo_tiny : ∀ᶠ δ in 𝓝[>] (0:ℝ),(E i).TinyMove (E (prev i)) (𝒪 δ) i := by
  filter_upwards [u.echo_gap hj,u.echo_cost hg hs h hM hA hp hd (i:=i),
    u.echo_cost hg hs h hM hA hp hd (i:=prev i)] with δ hh h₁ h₂
  have ht₁ : 𝒪 δ ≤ e δ := inf_le_left
  have ht₂ : 𝒪 δ ≤ (X).part A p (prev i) δ := inf_le_right
  obtain ⟨t,ht,C,hC⟩ := hh
  refine scene_tiny hg (h₁.2.2.1.mono_left ht₁) (h₂.2.2.1.mono_left ht₂) (C:=C) ht ?_
  exact hC.mono fun _ hv => (norm_sub_rev _ _).trans_le hv

theorem Rows.lower_charge : ∀ᶠ δ in 𝓝[>] (0:ℝ),∃ t > (0:ℝ),∀ᶠ x in 𝒪 δ,
    defectSize 2 (τ (prev i) x) (z x) ≤ Real.exp (-t*(E i).depthCost i x) := by
  filter_upwards [u.echo_tiny hg hs h hM hA hp hd hj,u.echo_damping hg hs h hM hA hp hd j (i:=prev i),
    u.echo_cost hg hs h hM hA hp hd (i:=i)] with δ hh hD hC
  have ht₁ : 𝒪 δ ≤ e δ := inf_le_left
  have ht₂ : 𝒪 δ ≤ (X).part A p (prev i) δ := inf_le_right
  obtain ⟨t,ht,hD⟩ := hD.1
  obtain ⟨s,hs,hE⟩ := (hC.2.1.mono ht₁).charge hj (by positivity : 0 < t/8)
  refine ⟨s,hs,?_⟩
  filter_upwards [hh.covers (hC.1.mono ht₁),hD.filter_mono ht₂,hE] with x hx hh he
  exact he _ (hx.2.jet (prev_lt hj).le ht.le hh)

end Deck
end Hilbert16.Flags.Layout

