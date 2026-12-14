module

public import Hilbert16.Flags.DeckOrigin
public import Hilbert16.Flags.DeckBounds
public import Hilbert16.Flags.Segment.Tracks

@[expose] public section

/-! Every sample in a moving sector is receding. Restricting
each protected stage yields a high-order independent trial. -/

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

variable {U q R₀ : ℝ} {T : L.Roaming m A R₀ U q 0}
local notation "ℛ" => Moving.points T 0 (Moving.zone T i)

local notation "C" => D.channel bg i T
local notation "t" => (i.val+1)
local notation "g" => D.actual bg ε t

variable [l.NeBot] (h : D.At bg ε T) (hR : R₀ ≤ B)
include h hR in
lemma At.late : ℛ ≤ Ω := by
  rcases m.eq_or_neBot with hm|hm
  · simp [Moving.points,hm]
  let F := D.pilot B (0:ι→ℝ)
  refine (show ℛ ≤ F.points 2 from le_inf inf_le_left (le_principal_iff.mpr ?_)).trans strips
  filter_upwards [(T.here 0 (T.zone 0)).filter_mono (T.zone_le (Fin.zero_le i) 0),(T.anchor _ _).eventually h] with x hx hh
  have hz := (T.D x.1).zone_sector 0 hx.1
  refine ⟨le_trans (neg_le_neg hR) hz.1,?_⟩
  change |x.2.im| * L.rate (D.a x.1) (fun _ _ => 0) 0 x.2.re ≤ 2
  rw [← hh.1,L.zero_rate_eq _ _ (T.b x.1)]
  exact hz.2.1

structure Bounds (D : L.Deck m ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (y : ι→ℝ) (A B p U ε : ℝ) (d : ℕ) : Prop where
  small : ε ∈ Ioc 0 (1/5)
  back : ∀ᶠ x in late m B,∀ i,x.2 ∈ L.targetZone (D.a x.1) (background bg (D.shift bg ε 0) x.1) A B U i →
      x.2 ∈ L.targetZone (D.a x.1) (background bg D.seed x.1) A B p i
  stages : ∀ v (s : Filter (β × ℂ)) (hm : Tendsto id s (late m B)),
    (∀ᶠ x in s,D.protectedAt bg B A p v x) →
      ((D.stage bg B ε v).reindex hm).Sampling bg y d ∧
        ((D.sample bg B).reindex hm).Shift ((D.stage bg B ε v).reindex hm) d
  gap : ∀ i,i ≠ 0 → (D.stage bg B ε (i.val+1)).TinyMove (D.stage bg B ε 0) (D.zone bg B i A p) i ∧
    (D.stage bg B ε (i.val+1)).CoordinateBudget (D.zone bg B i A p) i
  jets : ∀ v (s : Filter (β × ℂ)),s ≤ late m B → (∀ᶠ x in s,D.protectedAt bg B A p v x) →
    RecedingJets s (lift y) 2 (D.shift bg ε v ∘ Prod.fst) Prod.snd

variable (H : D.Data bg y M A B p d k) (hU : 2 ≤ U) (hu : U < p)
include H hU hu in
theorem Data.ranges : ∀ᶠ ε in 𝓝[>] (0:ℝ),D.Bounds bg y A B p U ε d := by
  have ht : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ j,j ≠ 0 → (R ε (j.val+1)).TinyMove (R ε 0) (D.zone bg B j A p) j ∧
      (R ε (j.val+1)).CoordinateBudget (D.zone bg B j A p) j := by
    refine eventually_all.mpr fun j => ?_
    by_cases hj : j=0
    · exact .of_forall fun _ he => (he hj).elim
    exact (H.draft.protected_gap H.analytic H.symmetry H.rows H.fixed H.ample H.low
      (by linarith [H.room]) hj).mono fun _ hv _ => hv
  filter_upwards [TestPath.small_parameters (by norm_num : (0:ℝ)<1/5),H.original_zone hU hu,
    H.draft.stages H.analytic H.symmetry H.rows H.fixed H.ample H.low,ht,H.recedes] with ε he hb hs hg hj
  exact ⟨he,hb,hs,hg,hj⟩

variable (G : D.Bounds bg y A B p U ε d)
include h hR G
lemma Bounds.zone : ℛ ≤ D.zone bg B i A p := by
  have ht := h.late (i:=i) hR
  refine le_inf ht (le_principal_iff.mpr ?_)
  filter_upwards [G.back.filter_mono ht,(h.origin (i:=i)).zone] with x hx he
  exact hx i ⟨⟨(neg_le_neg hR).trans he.1.1,he.1.2⟩,he.2⟩

lemma Bounds.protected : ∀ᶠ x in ℛ,D.protectedAt bg B A p t x :=
  (zone.here.filter_mono (G.zone h hR)).mono fun _ hv => Or.inr ⟨i,rfl,hv⟩

lemma Bounds.sample (v : ℕ) (hv : ∀ᶠ x in ℛ,D.protectedAt bg B A p v x) :
    (C ε v).Sampling bg y d ∧ (D.view bg i T D.seed).Shift (C ε v) d := by
  have ht := tendsto_id.mono_left (h.late (i:=i) hR)
  obtain ⟨ha,hb⟩ := G.stages v ℛ ht hv
  exact ⟨view_sampling ht ha,view_shift ht hb⟩

include H hu
theorem Bounds.trial : T.MasterTrial y bg i g := by
  have ha := G.sample h hR (i:=i) 0 (.of_forall fun _ => .inl rfl)
  have hb := G.sample h hR t (G.protected h hR)
  refine h.origin.trial (by have := H.reserve;omega : 2 ≤ d) (by linarith [H.room] : U ≤ (d:ℝ)) ha.1 hb.1 ?_ (channel_reads _).eventuallyEq
  exact view_compose ha.2.symm hb.2

theorem Bounds.tracks : T.Tracks i g := by
  by_cases hi : i=0
  · subst i
    exact (G.trial h hR H hu).tracks_zero
  have hz := G.zone h hR (i:=i)
  obtain ⟨he,hg⟩ := G.gap i hi
  have hv : (C ε t).TinyMove (C ε 0) ℛ i :=
    ⟨rfl,rfl,fun j hj hh => by obtain ⟨s,hs,K,hK⟩ := he.gap j hj hh;exact ⟨s,hs,K,hK.filter_mono hz⟩⟩
  have hh := hg.mono hz
  exact h.origin.tracks (channel_reads _).eventuallyEq ⟨hv,hh.large,hh.growth⟩

end Deck
end Hilbert16.Flags.Layout


