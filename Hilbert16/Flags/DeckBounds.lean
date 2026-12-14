module

public import Hilbert16.Flags.DeckData
public import Hilbert16.Flags.DeckHigh
public import Hilbert16.Flags.PilotStrip
public import Hilbert16.Flags.Intrinsic.VectorDefect

@[expose] public section

/-! Uniform control on the master strip. The shape of the
strip depends on the slowest, free scale only. -/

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

open CauchyGreen
variable {W R₀ : ℝ}
def pilot (D : L.Deck m ι) (B : ℝ) (y : ι→ℝ) : L.Pilot m B y :=
  ⟨D.a,D.far,fun _ _ => lift y,ForwardArc.stationary y tendsto_const_nhds _⟩
local notation "F" => (D.pilot B y)
local notation "μ" => (Pilot.points (D.pilot B y) W)
variable [l.NeBot] (H : D.Data bg y M A B p d k)
lemma strips : μ ≤ Ω :=
  tendsto_id'.mp (late.arrives ((F).base W) ((F).lower W) ((F).height W))
include H

theorem Data.master_jets : ∀ᶠ ε in 𝓝[>] (0:ℝ),RecedingJets Ω (lift y) 2 (V ε 0 ∘ Prod.fst) Prod.snd :=
  H.recedes.mono fun _ ht => ht 0 Ω le_rfl (.of_forall fun _ => .inl rfl)

lemma Data.symmetric : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ᶠ x in Ω,∀ j,L.dep j →
    b ε 0 x.1 j (conj x.2) = conj (b ε 0 x.1 j x.2) := by
  filter_upwards [H.draft.mirror H.analytic H.symmetry H.rows H.fixed H.ample H.low,H.master_jets] with ε he hj
  filter_upwards [he,hj.value.eventually H.symmetry] with x he hs j hj
  change bg j (V ε 0 x.1 (conj x.2)) = _
  rw [he]
  exact hs j hj

def BoundAt (a : ℂ → ℂ) (z : ℂ) (K : ℝ) : Prop :=
  ContDiffAt ℝ 2 a z ∧ (∀ j ≤ 2,‖iteratedFDeriv ℝ j a z‖ ≤ K) ∧ ‖dbar a z‖ ≤ K*|z.im|^3

lemma Data.bounds : ∀ᶠ ε in 𝓝[>] (0:ℝ),∃ K ≥ (0:ℝ),∀ᶠ x in Ω,∀ j,L.dep j → BoundAt (b ε 0 x.1 j) x.2 K := by
  filter_upwards [H.master_jets,eventually_all.mpr H.width] with ε ht hw
  have hrow (i) : ∃ K>0,∀ᶠ x in Ω,L.dep i → BoundAt (b ε 0 x.1 i) x.2 K := by
    by_cases hi : L.dep i
    swap
    · exact ⟨1,one_pos,.of_forall fun _ hh => (hi hh).elim⟩
    have hg := ht.comp (H.analytic i hi).restrictScalars.contDiffAt
    obtain ⟨C,hC,hb⟩ := ht.vector_defect (H.analytic i hi)
    let K := ‖bg i (lift y)‖ + 1 + 20*C
    have hK : ‖bg i (lift y)‖ < K := by unfold K;linarith
    have hk : 0 < K := (norm_nonneg _).trans_lt hK
    refine ⟨K,hk,?_⟩
    filter_upwards [hb,eventually_all.mpr hw,hg.smooth,hg.value.norm.eventually_le_const hK,
      (hg.jets 1 (by omega) one_le_two).eventually_le_const hk,(hg.jets 2 (by omega) le_rfl).eventually_le_const hk]
      with x hb hw hs h₀ h₁ h₂ _
    refine ⟨hs,fun j hj => ?_,(val_le_jetNorm _ _).trans ?_⟩
    · rcases (by omega : j=0 ∨ j=1 ∨ j=2) with rfl|rfl|rfl
      · rw [norm_iteratedFDeriv_zero];exact h₀
      · exact h₁
      exact h₂
    refine (hb (20*|x.2.im|^3) (by positivity) (fun j => ?_)).trans ?_
    · rw [← defectSize_one]
      exact hw j 0 (Or.inl rfl)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by unfold K;linarith [norm_nonneg (bg i (lift y))]) (by positivity)
  choose K hK ht using hrow
  obtain ⟨Y,hy⟩ := (finite_range K).bddAbove
  refine ⟨Y,(hK 0).le.trans (hy (mem_range_self _)),?_⟩
  filter_upwards [eventually_all.mpr ht] with x ht j hj
  have hu := hy (mem_range_self j)
  exact ⟨(ht j hj).1,fun t h => ((ht j hj).2.1 t h).trans hu,((ht j hj).2.2).trans (mul_le_mul_of_nonneg_right hu (by positivity))⟩

lemma Data.base_thin : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ C : ℝ,0 ≤ C → ∀ᶠ x in Ω,
    x.2 ∈ L.targetZone (D.a x.1) (b₀ x.1) A B p i → L.baseJet (b ε 0 x.1) i x.2 ≤ Real.exp (-C*(X).rayValue i x) := by
  by_cases h₀ : i = 0
  · subst i
    refine .of_forall fun ε C _ => .of_forall fun x _ => ?_
    obtain ht|⟨j,hj,hd,ht⟩ := L.biggest_cases 0 (fun j => jetNorm (dbar (b ε 0 x.1 j)) x.2)
    · exact ht.trans_le (Real.exp_pos _).le
    exact (L.zero_free (le_antisymm hj (Fin.zero_le _) ▸ hd)).elim
  obtain ⟨S⟩ := H.draft.sampling.attains H.analytic H.symmetry
  have ht := Real.tendsto_exp_atTop.comp (S.ray_grows i)
  filter_upwards [H.master_jets,eventually_all.mpr fun j => H.draft.master_decay H.analytic H.symmetry
    H.rows H.more H.next H.fixed H.ample H.low H.radius j h₀ H.room] with ε hE hM C hC
  have hh (j) : ∀ᶠ x in Ω,x.2 ∈ L.targetZone (D.a x.1) (b₀ x.1) A B p i → L.dep j →
      jetNorm (dbar (b ε 0 x.1 j)) x.2 ≤ Real.exp (-C*(X).rayValue i x) := by
    by_cases hj : L.dep j
    swap
    · exact .of_forall fun _ _ he => (hj he).elim
    obtain ⟨K,hK,hK'⟩ := hE.vector_defect (H.analytic j hj)
    filter_upwards [hK',eventually_all.mpr fun t => hM t (C+1) (by linarith),ht.eventually_ge_atTop K] with x hk hm he hx _
    refine (hk (Real.exp (-(C+1)*(X).rayValue i x)) (Real.exp_pos _).le (fun t => ?_)).trans ?_
    · rw [← defectSize_one]
      exact hm t hx
    refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans_eq ?_
    rw [comp_apply,← Real.exp_add]
    congr 1
    ring
  filter_upwards [eventually_all.mpr hh] with x hh hx
  obtain ht|⟨j,_,hd,ht⟩ := L.biggest_cases i (fun j => jetNorm (dbar (b ε 0 x.1 j)) x.2)
  · exact ht.trans_le (Real.exp_pos _).le
  exact ht.trans_le (hh j hx hd)

end Deck
end Hilbert16.Flags.Layout


