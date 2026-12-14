module

public import Hilbert16.Flags.Deck
public import Hilbert16.Flags.LayerEcho

@[expose] public section

/-! Replacing just the real germ of a row leaves its active
samples unchanged and yields a matched family of test paths. -/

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
local notation "E" => D.echo bg B
local notation "sub" => (fun δ => (tendsto_id.mono_left TargetFamily.part_le : Tendsto id (e δ) Ω))

omit [l.NeBot] in
include u in
theorem Rows.echo_same : ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ᶠ x in e δ,
    (E i).ord x = D.row i x.1 x.2 ∧ (E i).point x = D.raw bg i x := by
  filter_upwards [u.near i] with δ ht
  obtain ⟨C,ht⟩ := ht
  filter_upwards [ht] with x ht
  have he : D.echoRow i x.1 x.2 = D.row i x.1 x.2 := by
    unfold echoRow
    split
    · rename_i hv
      rw [hv,abs_zero,zero_pow (by omega),mul_zero,norm_le_zero_iff,sub_eq_zero] at ht
      exact ht.symm
    rfl
  refine ⟨he,?_⟩
  rw [echo,scene_point,point,he]
  rfl

include hg h u in
theorem Rows.echo_sample : ∀ᶠ δ in 𝓝[>] (0:ℝ),
    ((E i).reindex (sub δ)).Sampling bg y d ∧ ((X).reindex (sub δ)).Shift ((E i).reindex (sub δ)) d := by
  filter_upwards [u.near i,u.echo_same (i:=i)] with δ ht hh
  obtain ⟨C,ht⟩ := ht
  refine (h.sampling.reindex (sub δ)).retarget hg rfl rfl (.of_forall fun _ _ _ => rfl)
    (.of_forall fun x j _ => Filter.Eventually.of_forall fun t => ?_) (IsBigO.of_bound C ?_)
  · change bg j (D.echoRow i x.1 t) = bg j (D.seed x.1 t)
    rw [echoRow,ofReal_im,ite_eq_left rfl]
  filter_upwards [ht,hh] with x ht hh
  change ‖(E i).ord x - D.seed x.1 x.2‖ ≤ C*‖|x.2.im|^(d+3)‖
  rwa [hh.1,Real.norm_of_nonneg (by positivity)]

include hg hs h u hM hA hp hd
theorem Rows.echo_cost : ∀ᶠ δ in 𝓝[>] (0:ℝ), (E i).CoordinateBudget (e δ) i ∧ (E i).EarlierCost (e δ) i ∧
    Tendsto (E i).ord (e δ) (𝓝 (lift y)) ∧
    Tendsto (fun x => (X).speed i x*‖(E i).path i x - (X).path i x‖) (e δ) (𝓝 0) ∧
    (E i).speed i =ᶠ[e δ] (X).speed i := by
  obtain ⟨S⟩ := h.sampling.attains hg hs
  filter_upwards [u.echo_sample hg h (i:=i)] with δ h
  obtain ⟨⟨Q,C,hq,hQ⟩,hU⟩ := h
  have ht : ∀ᶠ x in e δ,z x ∈ L.targetZone (a x) (b x) A B p i := TargetFamily.part_here.mono fun _ h => h.1
  have hS := S.reindex (sub δ)
  have hy := (hU.zone hS (by linarith [hM.large]) hp (lt_add_one _) (by linarith : p ≤ (d:ℝ)) ht).mono fun _ h => h.1
  have hb := hQ.budget_zone hq hg hs hM hA (by linarith : 2 ≤ p+1) hy
  refine ⟨⟨hb.large,hb.growth⟩,hQ.earlier_zone hq hg hs hM hA (by linarith : 2 ≤ p+1) hy,?_,?_,hU.speed i⟩
  · exact hq.target_limit.congr' hQ.target
  exact hU.cost hS (i:=i) (ht.mono fun _ h => h.1.2.1)


lemma Rows.priced : ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ t>0,∀ C,∀ᶠ x in e δ,
    L.Compensation i (D.raw bg i x) t (jetPrice i (D.raw bg i x) x.2 C) := by
  obtain ⟨S⟩ := h.sampling.attains hg hs
  filter_upwards [u.echo_same (i:=i),u.echo_sample hg h (i:=i),
    TestPath.small_parameters (by norm_num : (0:ℝ)<1/2)] with δ hh ht hδ t ht' C
  obtain ⟨⟨Q,_,hq,hQ⟩,hU⟩ := ht
  have hw := hU.active (S.reindex (sub δ)) (by linarith [hM.large] : 0 ≤ A) hp (lt_add_one _) (by linarith : p ≤ (d:ℝ))
    hδ.1.le (by linarith [hδ.2] : δ < 1) (TargetFamily.part_here («P»:=X) (i:=i))
  have h₀ : e δ ≤ ((E i).reindex (sub δ)).part A (p+1) i 1 := le_inf le_rfl (le_principal_iff.mpr hw)
  filter_upwards [hh,(hQ.priced_cost hq hg hs hM hA (by linarith : 2 ≤ p+1) ⟨one_pos,le_rfl⟩ ht' i C).filter_mono h₀] with x hx ht
  rw [← hx.2]
  exact ht
end Deck
end Hilbert16.Flags.Layout


