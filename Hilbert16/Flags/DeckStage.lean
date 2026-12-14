module

public import Hilbert16.Flags.DeckGate
public import Hilbert16.Flags.MasterMirror
public import Hilbert16.Flags.StageRoot

@[expose] public section

/-! The protected stages have a common real germ. The stage
belonging to an active point reads the exact restored row. -/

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

local notation "W" => D.shift bg
local notation "V" => D.stage bg B
include hg hs h u hM hA hp
variable (he : ε ∈ Ioc (0:ℝ) (1/5))

include he in
lemma Draft.axis : ∀ᶠ x in Ω,∀ t,W ε t x.1 =ᶠ[𝓝 (x.2.re:ℂ)] σ x.1 ∧
    W ε t x.1 ∘ ofReal =ᶠ[𝓝 x.2.re] D.seed x.1 ∘ ofReal := by
  filter_upwards [late.axis.eventually (h.tapers hg hs u hM hA hp he),u.axis] with x hx hs t
  have hu : W ε t x.1 =ᶠ[𝓝 (x.2.re:ℂ)] σ x.1 := by
    filter_upwards [eventually_all.mpr fun j => (hx.axis rfl (fun i => component (D.row i) j x.1) (component D.seed j x.1)).2 t]
      with v hv
    exact funext hv
  exact ⟨hu,(hu.comp_tendsto continuous_ofReal.continuousAt.tendsto).trans hs.2⟩

include he in
lemma Draft.own (i : Fin (n+1)) : ∀ᶠ x in D.active bg B i A p (ε/4),W ε (i.val+1) x.1 =ᶠ[𝓝 x.2] D.row i x.1 := by
  refine eventually_inf_principal.mpr ?_
  filter_upwards [h.tapers hg hs u hM hA hp he] with x hx hi
  exact (eventually_all.mpr fun j => hx.own (fun q => component (D.row q) j x.1) (component D.seed j x.1) hi).mono fun _ hh => funext hh

lemma Draft.mirror : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ᶠ x in Ω,W ε 0 x.1 (conj x.2) = conj ∘ W ε 0 x.1 x.2 := by
  filter_upwards [TestPath.small_parameters (by norm_num : (0:ℝ)<1/5),
    ArcCenters.taper_width.eventually (eventually_all.mpr u.regular)] with ε he hr
  filter_upwards [h.tapers hg hs u hM hA hp he,h.symmetric,h.jets.value.eventually hs,
    eventually_all.mpr fun i => eventually_inf_principal.mp (hr i)] with x ht hv hb hh
  have hw (j) (hj : L.dep j) : b x j (conj x.2) = conj (b x j x.2) := by
    change bg j (D.seed x.1 (conj x.2)) = _
    rw [hv]
    exact hb j hj
  exact funext fun j => ht.mirror (s:=fun i => component (D.row i) j x.1) (g:=component D.seed j x.1)
    (congrFun hv j) hw (fun i hi => congrFun (hh i hi).2 j)

lemma Draft.near : ∀ᶠ ε in 𝓝[>] (0:ℝ),∃ C ≥ 0,∀ᶠ x in Ω,∀ t,D.protectedAt bg B A p t x →
    ‖W ε t x.1 x.2 - D.seed x.1 x.2‖ ≤ C*|x.2.im|^(d+3) := by
  filter_upwards [TestPath.small_parameters (by norm_num : (0:ℝ)<1/5),
    ArcCenters.taper_width.eventually (eventually_all.mpr u.near)] with ε he hr
  choose C hc using hr
  let K := ∑ i,|C i|
  have hk : 0 ≤ K := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have ht (i) : C i ≤ K := (le_abs_self _).trans (Finset.single_le_sum (f:=fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  refine ⟨K,hk,?_⟩
  filter_upwards [h.tapers hg hs u hM hA hp he,eventually_all.mpr fun i => eventually_inf_principal.mp (hc i)] with x hx hh t hu
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  exact hx.near (fun i => component (D.row i) j x.1) (component D.seed j x.1) (by positivity)
    (fun i hi => (norm_le_pi_norm (D.row i x.1 x.2 - D.seed x.1 x.2) j).trans
      ((hh i hi).trans (mul_le_mul_of_nonneg_right (ht i) (by positivity)))) hu

theorem Draft.stages : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ t (s : Filter (β × ℂ)) (hm : Tendsto id s Ω),
    (∀ᶠ x in s,D.protectedAt bg B A p t x) →
    ((V ε t).reindex hm).Sampling bg y d ∧ ((X).reindex hm).Shift ((V ε t).reindex hm) d := by
  filter_upwards [h.near hg hs u hM hA hp,TestPath.small_parameters (by norm_num : (0:ℝ)<1/5)] with ε ht he t s hm hu
  obtain ⟨C,_,ht⟩ := ht
  refine (h.sampling.reindex hm).retarget hg rfl rfl (.of_forall fun _ _ _ => rfl) ?_ (IsBigO.of_bound C ?_)
  · filter_upwards [hm.eventually (h.axis hg hs u hM hA hp he)] with x hx j _
    exact (hx t).2.fun_comp (bg j)
  filter_upwards [hm.eventually ht,hu] with x ht hu
  change ‖W ε t x.1 x.2 - D.seed x.1 x.2‖ ≤ C*‖|x.2.im|^(d+3)‖
  rw [Real.norm_of_nonneg (by positivity)]
  exact ht t hu

end Deck
end Hilbert16.Flags.Layout


