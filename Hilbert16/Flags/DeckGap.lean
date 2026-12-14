module

public import Hilbert16.Flags.DeckCharge
public import Hilbert16.Flags.DeckStage
public import Hilbert16.Flags.StageGap

@[expose] public section

/-! The active row and master differ at a protected point
only in the adjacent interpolation at the protected level. -/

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

def zone (D : L.Deck m ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (B : ℝ) (i : Fin (n+1)) (A p : ℝ) :=
  late m B ⊓ 𝓟 {x | x.2 ∈ L.targetZone (D.a x.1) (background bg D.seed x.1) A B p i}
local notation "R" => (D.stage bg B)
local notation "𝒵" => D.zone bg B i A p

omit [l.NeBot] [Fintype ι] in
lemma zone.here : ∀ᶠ x in 𝒵,z x ∈ L.targetZone (a x) (b x) A B p i :=
  eventually_inf_principal.mpr (.of_forall fun _ h => h)

variable (hj : i ≠ 0)
include hg hs h u hM hA hp hj
lemma Draft.shift_gap : ∀ᶠ ε in 𝓝[>] (0:ℝ),∃ t>0,∃ C,∀ᶠ x in 𝒵,
    ‖(R ε 0).ord x - (R ε (i.val+1)).ord x‖ ≤ Real.exp (C-t*height i ((R ε (i.val+1)).point x)) := by
  filter_upwards [ArcCenters.taper_width.eventually (u.gap i hj),
    TestPath.small_parameters (by norm_num : 0 < (1:ℝ)/5)] with ε hh he
  obtain ⟨t,ht,C,hC⟩ := hh
  refine ⟨t,ht,C,eventually_inf_principal.mpr ?_⟩
  filter_upwards [h.tapers hg hs u hM hA hp he,TargetFamily.of_overlap hC] with x ht hC hx
  let s := fun j q => component (D.row q) j x.1
  let g := fun j => component D.seed j x.1
  by_cases hh : ∀ q,i < q → D.gates bg ε x.1 q =ᶠ[𝓝 x.2] 0
  · have hw : D.shift bg ε (i.val+1) x.1 x.2 = D.row i x.1 x.2 :=
      funext fun j => (fullBlend_own (s j) (g j) hh).eq_of_nhds
    have hZ : (R ε (i.val+1)).point x = D.raw bg i x := by
      rw [stage,scene_point,point,hw];rfl
    rw [hZ]
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr fun j => ?_
    change ‖fullBlend (L.gates (a x) (b x) ε) (s j) (g j) 0 (z x) - fullBlend (L.gates (a x) (b x) ε) (s j) (g j) (i.val+1) (z x)‖ ≤ _
    obtain he|⟨h₁,h₂,he,hb⟩ := ht.gap (s j) (g j) hx hj
    · exact (by rw [he.eq_of_nhds,sub_self,norm_zero];positivity)
    rw [he.eq_of_nhds,hb.eq_of_nhds]
    apply mixture_near (L.taper_range (a x) (b x) i ε (z x))
    · rw [sub_self,norm_zero];positivity
    rw [norm_sub_rev]
    exact (norm_le_pi_norm (D.row i x.1 x.2 - D.row (prev i) x.1 x.2) j).trans (hC h₁ h₂)
  obtain h₀|⟨q,hq⟩ := highest_cases (D.gates bg ε x.1) x.2
  · exact (hh fun j _ => h₀ j).elim
  have hi : i < q := lt_of_not_ge fun h => hh fun j hj => hq.2 _ (h.trans_lt hj)
  have hw : (R ε 0).ord x = (R ε (i.val+1)).ord x := funext fun j =>
    ((ht.mixture_at (s j) (g j) hq (Nat.zero_le _)).trans (ht.mixture_at (s j) (g j) hq hi).symm).eq_of_nhds
  rw [hw,sub_self,norm_zero]
  positivity

include hd
theorem Draft.protected_gap : ∀ᶠ ε in 𝓝[>] (0:ℝ),
    (R ε (i.val+1)).TinyMove (R ε 0) 𝒵 i ∧ (R ε (i.val+1)).CoordinateBudget 𝒵 i := by
  have hz : ∀ᶠ x in 𝒵,z x ∈ L.targetZone (a x) (b x) A B p i := zone.here
  have h₀ : Tendsto id 𝒵 Ω := tendsto_id.mono_left inf_le_left
  obtain ⟨S⟩ := (h.sampling.reindex h₀).attains hg hs
  filter_upwards [h.shift_gap hg hs u hM hA hp hj,h.stages hg hs u hM hA hp] with ε ht ha
  obtain ⟨⟨Q,C,hq,hQ⟩,hU⟩ := ha (i.val+1) 𝒵 h₀ (hz.mono fun _ h => Or.inr ⟨i,rfl,h⟩)
  obtain ⟨⟨V,_,hr,hR⟩,_⟩ := ha 0 𝒵 h₀ (.of_forall fun _ => Or.inl rfl)
  have hy := hU.zone S (by linarith [hM.large] : 0 ≤ A) hp (lt_add_one _) (by linarith : p ≤ (d:ℝ)) hz
  have hb := hQ.budget_zone hq hg hs hM hA (by linarith : 2 ≤ p+1) (hy.mono fun _ h => h.1)
  obtain ⟨t,ht,_,he⟩ := ht
  exact ⟨scene_tiny hg (hq.target_limit.congr' hQ.target) (hr.target_limit.congr' hR.target) ht he,hb.large,hb.growth⟩

end Deck
end Hilbert16.Flags.Layout

