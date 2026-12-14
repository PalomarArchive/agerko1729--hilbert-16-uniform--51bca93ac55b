module

public import Hilbert16.Flags.SeamProbe
public import Hilbert16.Flags.SeamTerminal

@[expose] public section

/-! Estimates with an explicit rate transfer from the
moving family to each late individual anchor. -/

noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "R" => ℝ × (ι → ℝ)
local notation "E" => ℂ × (ι → ℂ)
local notation "Z" => (α × ℝ) × (ι → ℝ)
local notation "Ω" => SProd.sprod e (𝓝 y)
variable {a : β → α} {u : β→ℝ} {φ : β→ℂ→ι→ℂ} {N : ℕ} {F G : α → ℂ × (ι→ℂ) → ℂ}
local notation "z₀" => (ofReal ∘ u)
variable {l : Filter α} {B : ℝ}
local notation "𝒞" => (α × ℝ) × (ℂ → (ι→ℂ))

variable {P : (ι→ℂ) → ℂ} {τ : α × ℝ → ℝ}
local notation "𝒫" => probes e y N
local notation "𝓤" => readArc F a φ


def Comparison (e : Filter (α × ℝ)) (y : ι→ℝ) (F : α → E → ℂ) (P : Y → ℂ) (N : ℕ) (τ : α × ℝ → ℝ) : Prop :=
  ∀ᶠ x in probes e y N,∀ k ≤ N,
    ‖iteratedDeriv k (F x.1.1 ∘ arc x.2 - P ∘ x.2) (x.1.2:ℂ)/(k.factorial:ℂ)‖ ≤ τ x.1

lemma Comparison.each (h : Comparison (moving l B) y F P N τ) : ∀ᶠ a in l,Comparison (fixed a) y F P N τ :=
  fixed_probes h

theorem Comparison.observes (h : Comparison e y F P N τ) (hP : AnalyticAt ℂ P (lift y))
    (ht : Tendsto τ e (𝓝 0)) (hf : ∀ᶠ x in Ω,AnalyticAt ℂ (F x.1.1) (enter (parameter x))) :
    Observes e y F (P (lift y)) N := by
  intro β m a u φ ha hc
  let U := readArc F a φ
  have hp := hc.terminal hP
  have hh := (hc.probes ha).eventually h
  have hg : ∀ᶠ x in m,AnalyticAt ℂ (U x) (u x:ℂ) := by
    filter_upwards [(hc.reaches ha).eventually hf,hc.enter (a:=a),hc.regular] with x hf he hc
    exact hf.comp_of_eq (analyticAt_id.prod hc.1) he.symm
  have hu (k : ℕ) (hk : k ≤ N) :
      Tendsto (fun x => iteratedDeriv k (U x) (u x:ℂ) - iteratedDeriv k (P ∘ φ x) (u x:ℂ)) m (𝓝 0) := by
    have hj : Tendsto (fun x => iteratedDeriv k (U x - P ∘ φ x) (u x:ℂ)/(k.factorial:ℂ)) m (𝓝 0) :=
      squeeze_zero_norm' (hh.mono fun _ hx => hx k hk) (ht.comp ha)
    have hd := hj.mul_const (k.factorial:ℂ)
    rw [zero_mul] at hd
    refine hd.congr' ?_
    filter_upwards [hg,hp.hol] with x hx hp
    change AnalyticAt ℂ (P ∘ φ x) (u x:ℂ) at hp
    rw [div_mul_cancel₀ _ (by exact_mod_cast k.factorial_ne_zero),iteratedDeriv_sub hx.contDiffAt hp.contDiffAt]
  refine ⟨hg,?_,fun k hk hN => ?_⟩
  · have ht := (hu 0 (by omega)).add hp.limit
    simp only [iteratedDeriv_zero,comp_apply,sub_add_cancel,zero_add] at ht
    exact ht
  have ht := (hu k hN).add (hp.positive k hk hN)
  simp only [speed,comp_apply,sub_add_cancel,zero_add] at ht
  exact ht

theorem Observes.value {c : ℂ} (h : Observes e y F c N) : Tendsto (readField F) Ω (𝓝 c) := by
  let g := fun x : Z => fun _ : ℂ => lift x.2
  have ht : Curves Ω (fun x : Z => x.1.2) g y N := by
    refine ⟨.of_forall fun _ => ⟨analyticAt_const,.of_forall fun _ => rfl⟩,
      (analytic_lift y).continuousAt.tendsto.comp tendsto_snd,fun k hk _ => ?_⟩
    simp [g,iteratedDeriv_const,hk.ne']
    exact tendsto_const_nhds
  exact (h (a:=fun x : Z => x.1.1) tendsto_fst ht).limit

end Hilbert16.Flags.RealProfile


