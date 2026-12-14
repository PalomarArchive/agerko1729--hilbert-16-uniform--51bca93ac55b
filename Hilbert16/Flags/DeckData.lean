module

public import Hilbert16.Flags.DeckGap
public import Hilbert16.Flags.DeckRecede
public import Hilbert16.Flags.MasterLocal

@[expose] public section

/-! Common hypotheses at the two forward ranges and margins
needed to obtain a drifting master. -/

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

variable {M : ℝ} 
local notation "X" => D.sample bg B
local notation "R" => D.stage bg B
local notation "V" => D.shift bg
local notation "b" => (fun ε t => background bg (V ε t))
local notation "b₀" => (background bg D.seed)

structure Data (D : L.Deck m ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (y : ι→ℝ) (M A B p : ℝ) (d k : ℕ) : Prop where
  analytic : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y)
  symmetry : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z)
  draft : D.Draft bg B y d
  rows : D.Rows bg B A p d
  more : D.Draft bg (B+1) y d
  next : D.Rows bg (B+1) A (p+1) d
  fixed : L.Fixed M
  ample : M ≤ A
  low : 2 ≤ p
  radius : p ≤ (k:ℝ)
  seam : SeamJets m B y (D.row (Fin.last n))
  room : p+5 ≤ (d:ℝ)
  reserve : 13+(k+3)*2 < d

variable [l.NeBot] (H : D.Data bg y M A B p d k)
include H

theorem Data.recedes : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ t (s : Filter (β × ℂ)),s ≤ Ω →
    (∀ᶠ x in s,D.protectedAt bg B A p t x) → RecedingJets s (lift y) 2 (V ε t ∘ Prod.fst) Prod.snd :=
  H.draft.recedes H.analytic H.symmetry H.rows H.more H.next H.fixed H.ample H.low H.radius H.seam H.room H.reserve

theorem Data.axis (he : ε ∈ Ioc (0:ℝ) (1/5)) : ∀ᶠ x in Ω,∀ t,AnalyticAt ℂ (V ε t x.1) (x.2.re:ℂ) ∧
    V ε t x.1 ∘ ofReal =ᶠ[𝓝 x.2.re] D.seed x.1 ∘ ofReal := by
  filter_upwards [H.rows.axis,H.draft.axis H.analytic H.symmetry H.rows H.fixed H.ample H.low he] with x hx ht t
  exact ⟨hx.1.congr (ht t).1.symm,(ht t).2⟩

theorem Data.seam_rule (he : ε ∈ Ioc (0:ℝ) (1/5)) :
    ∀ᶠ x in Ω,∀ t i,L.realPath (D.a x.1) (b ε t x.1) i =ᶠ[𝓝 x.2.re] L.realPath (D.a x.1) (b₀ x.1) i := by
  filter_upwards [H.axis he] with x hx u i
  filter_upwards [(hx u).2] with t ht
  exact congrArg re (L.path_eq_at (fun j _ => congrArg (bg j) ht) i)

theorem Data.master_sample : ∀ᶠ ε in 𝓝[>] (0:ℝ),(R ε 0).Sampling bg y d ∧ (X).Shift (R ε 0) d := by
  filter_upwards [H.draft.stages H.analytic H.symmetry H.rows H.fixed H.ample H.low] with ε ht
  exact ht 0 Ω tendsto_id (.of_forall fun _ => .inl rfl)

theorem Data.original_zone {q : ℝ} (hq : 2 ≤ q) (hp : q < p) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ᶠ x in Ω,∀ i,x.2 ∈ L.targetZone (D.a x.1) (b ε 0 x.1) A B q i →
      x.2 ∈ L.targetZone (D.a x.1) (b₀ x.1) A B p i := by
  filter_upwards [H.master_sample] with ε hh
  obtain ⟨S⟩ := hh.1.attains H.analytic H.symmetry
  refine eventually_all.mpr fun i => ?_
  let K := {x : β × ℂ | x.2 ∈ L.targetZone (D.a x.1) (b ε 0 x.1) A B q i}
  have he : Tendsto id (Ω ⊓ 𝓟 K) Ω := tendsto_id.mono_left inf_le_left
  have hz : ∀ᶠ x in Ω ⊓ 𝓟 K,x.2 ∈ L.targetZone (D.a x.1) (b ε 0 x.1) A B q i := le_principal_iff.mp inf_le_right
  have ht := (hh.2.symm.reindex he).zone (S.reindex he) (H.fixed.pos.le.trans H.ample) hq hp
    (by linarith [H.room] : q ≤ (d:ℝ)) hz
  exact eventually_inf_principal.mp (ht.mono fun _ h => h.1)

open CauchyGreen

theorem Data.width (j : ι) : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ᶠ x in Ω,∀ t,D.protectedAt bg B A p t x →
    defectSize 1 (component (V ε t) j x.1) x.2 ≤ 20*|x.2.im|^3 := by
  obtain ⟨C,hC⟩ := H.draft.defect j
  have hV : ∀ᶠ x in Ω,defectSize 1 (component D.seed j x.1) x.2 ≤ 2*|x.2.im|^3 := by
    filter_upwards [hC,late.absorb (by have := H.reserve;omega : 3 < d) C] with x hx ht
    unfold defectSize
    refine ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (show 1+1 ≤ 2+1 by omega))
        (fun _ _ _ => norm_nonneg _)).trans (hx.trans ht)).trans ?_
    exact le_mul_of_one_le_left (by positivity) one_le_two
  filter_upwards [H.draft.blend_cap H.analytic H.symmetry H.rows H.more H.next H.fixed H.ample H.low H.radius j H.room,
    TestPath.small_parameters (by norm_num : 0 < (1:ℝ)/5)] with ε hh he
  filter_upwards [hh 3 H.reserve,hV,(H.draft.seed_recedes j).smooth,H.axis he] with x hh hV hs hA t hu
  by_cases hv : x.2.im = 0
  · have ha : AnalyticAt ℂ (component (V ε t) j x.1) x.2 := by
      rw [← recover hv]
      exact ((ContinuousLinearMap.proj j : (ι→ℂ) →L[ℂ] ℂ).analyticAt _).comp (hA t).1
    rw [defectSize_holo ha]
    positivity
  have hh := hh t hu hv
  have hc := dbar_jet_add hh.smooth hs
  change jetNorm (dbar (component (V ε t) j x.1 - component D.seed j x.1 + component D.seed j x.1)) x.2 ≤ _ at hc
  rw [sub_add_cancel,← defectSize_one] at hc
  rw [defectSize_one] at hV
  exact hc.trans ((add_le_add hh.defect hV).trans_eq (by ring))

end Deck
end Hilbert16.Flags.Layout

