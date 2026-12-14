module

public import Hilbert16.Flags.ArcPolicy
public import Hilbert16.Flags.MasterLocal
public import Hilbert16.Flags.MasterMirror

@[expose] public section

/-! The scalar solution defines smooth, symmetric background
data on a forward strip measured at the slowest speed. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}
variable {bg : Fin (n+1) → (ι→ℂ) → ℂ} {w : ι → ℝ} {F : Tree n (ι→ℂ) (n+1)} {d : ℕ} {A M p W : ℝ}
namespace Pilot
variable [l.NeBot] (P : L.Pilot m B y) (W : ℝ) (H : L.ArcPolicy bg y w F M A) (hr : ArcReserve p d)
local notation "R" => P.sweep W
local notation "v" => (im ∘ (Prod.snd : β × ℂ → ℂ))
local notation "X" => P.original W bg w F d
local notation "Y" => P.stages W bg w F d
local notation "μ" => P.points W
local notation "b" => P.background bg w F d
local notation "s" => P.input bg w F d
local notation "b'" => (fun x j => bg j ∘ P.draft bg w F d x)
include H hr
open CauchyGreen

lemma recession : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ (u : ℕ) (q : Filter (β × ℂ)),q ≤ μ →
    (∀ᶠ x in q,P.protectedAt bg w F d A p u x) → RecedingJets q (lift y) 2 (s ε u ∘ Prod.fst) Prod.snd := by
  obtain ⟨_,_,hp⟩ := H.pivot
  obtain ⟨k,hk,hN⟩ := hr.jets
  have ht := (P.equipped W).1.joined_recedes H.analytic H.conj_bg hp H.real_in (P.equipped W).2 (P.height W)
    H.fixed H.enough hr.low hr.room H.freeze hk
  rw [P.target W] at ht
  exact ht.mono fun ε he => he 2 (by omega)

lemma axis {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/5)) :
    ∀ᶠ x in μ,∀ u,AnalyticAt ℂ (s ε u x.1) x.2.re ∧
      s ε u x.1 ∘ ofReal =ᶠ[𝓝 x.2.re] P.draft bg w F d x.1 ∘ ofReal := by
  obtain ⟨_,_,hp⟩ := H.pivot
  exact (P.equipped W).1.joined_axis H.analytic H.conj_bg hp H.real_in (P.equipped W).2 H.fixed H.enough hr.low hr.room he

lemma symmetric : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ᶠ x in μ,∀ j,L.dep j →
    b ε 0 x.1 j (conj x.2) = conj (b ε 0 x.1 j x.2) := by
  obtain ⟨_,_,hp⟩ := H.pivot
  have hφ : ∀ᶠ x in μ,P.φ x.1 (conj ((R).atHeight v x)) = conj ∘ P.φ x.1 ((R).atHeight v x) := by
    rw [P.target W]
    exact ((P.base W).eventually P.forward.reflection |>.and (P.window W)).mono fun x h => h.1 _ h.2
  have ht := (P.equipped W).1.master_mirror H.analytic H.conj_bg hp H.real_in (P.equipped W).2 (P.height W)
    H.fixed H.enough hr.low hr.room H.freeze H.reflection hφ
  rw [P.target W] at ht
  filter_upwards [P.recession W H hr,ht] with ε h ht
  have h₀ := h 0 μ le_rfl (.of_forall fun _ => Or.inl rfl)
  filter_upwards [ht,h₀.value.eventually H.conj_bg] with x ht hs j hj
  exact (congrArg (bg j) ht).trans (hs _ hj)

lemma bounds : ∃ D ≥ (0:ℝ),∀ᶠ ε in 𝓝[>] (0:ℝ),∀ᶠ x in μ,∀ j,L.dep j →
    ContDiffAt ℝ 2 (b ε 0 x.1 j) x.2 ∧ (∀ k ≤ 2,‖iteratedFDeriv ℝ k (b ε 0 x.1 j) x.2‖ ≤ D) ∧
    ‖dbar (b ε 0 x.1 j) x.2‖ ≤ D*|x.2.im|^3 := by
  let G := fun j => max (‖bg j (lift y)‖+1) ((‖fderiv ℂ (bg j) (lift y) (lift w)‖+1)*20)
  obtain ⟨D,hD⟩ := (finite_range G).bddAbove
  have hD' (j) : 0 < G j := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hpos := (hD' 0).trans_le (hD (mem_range_self 0))
  refine ⟨D,hpos.le,?_⟩
  obtain ⟨_,_,hp⟩ := H.pivot
  obtain ⟨k,hk,hN⟩ := hr.jets
  have ha := (P.equipped W).1.background_error H.analytic H.conj_bg hp H.real_in (P.equipped W).2 (P.height W)
    H.fixed H.enough hr.low hr.room H.freeze hk hN
  have hb := (P.equipped W).1.switched_width H.analytic H.conj_bg hp H.real_in (P.equipped W).2 (P.height W)
    H.fixed H.enough hr.low hr.room H.freeze hk hN
  rw [P.target W] at ha hb
  filter_upwards [P.recession W H hr,ha,hb] with ε h ha hb
  have h₀ := h 0 μ le_rfl (.of_forall fun _ => Or.inl rfl)
  refine eventually_all.mpr fun j => ?_
  by_cases hj : L.dep j
  swap
  · exact .of_forall fun _ he => (hj he).elim
  have hk := h₀.comp (H.analytic j hj).restrictScalars.contDiffAt
  have hD := hD (mem_range_self j)
  have hK : ‖bg j (lift y)‖ < D := (lt_add_one _).trans_le ((le_max_left _ _).trans hD)
  filter_upwards [ha,hb,hk.smooth,hk.value.norm.eventually_le_const hK,
    (hk.jets 1 (by omega) one_le_two).eventually_le_const hpos,(hk.jets 2 (by omega) le_rfl).eventually_le_const hpos]
      with x ha hb hs h₀ h₁ h₂ _
  refine ⟨hs,fun k hk => ?_,(val_le_jetNorm _ _).trans ((ha j hj).trans ?_)⟩
  · rcases (by omega : k=0 ∨ k=1 ∨ k=2) with rfl|rfl|rfl
    · rw [norm_iteratedFDeriv_zero];exact h₀
    · exact h₁
    exact h₂
  refine (mul_le_mul_of_nonneg_left (hb 0 (Or.inl rfl)) (by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hD) (by positivity)

end Pilot
end Hilbert16.Flags.Layout

