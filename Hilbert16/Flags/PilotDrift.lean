module

public import Hilbert16.Flags.PilotRegular
public import Hilbert16.Flags.Drifting.Proxy

@[expose] public section

/-! From receding strip estimates to a symmetric drifting
background on the forward range. -/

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

variable {R₀ : ℝ} (hR : R₀+1 ≤ B) (hw : 2 ≤ W)
include hR hw
omit [l.NeBot] H hr hw in
lemma strip_of_window {x : β} {z : ℂ} {c : Fin (n+1) → ℂ → ℂ}
    (h : z ∈ L.driftWindow (P.a x) c R₀ W) : z ∈ P.strip W x := by
  refine ⟨by linarith [h.1],?_⟩
  rw [L.zero_rate_eq _ _ c]
  exact h.2

theorem drifting : ∃ D ≥ (0:ℝ),∀ᶠ ε in 𝓝[>] (0:ℝ),∀ᶠ x in m,
    L.Drifting (P.a x) (b ε 0 x) R₀ W D ∧ L.WideDecay (P.a x) (b ε 0 x) R₀ W D := by
  obtain ⟨D,hD,hb⟩ := P.bounds W H hr
  refine ⟨D,hD,?_⟩
  filter_upwards [P.symmetric W H hr,hb,P.recession W H hr,TestPath.small_parameters (by norm_num : 0 < (1:ℝ)/5)]
    with ε hs hb h₀ he
  have ha := P.axis W H hr he
  have h₀ := h₀ 0 μ le_rfl (.of_forall fun _ => Or.inl rfl)
  have hg := ArcCenters.near_background H.analytic h₀.value
  have hd := P.far.eventually (eventually_all.mpr (L.drift_slab R₀ W D le_rfl))
  filter_upwards [(P.every W).mp hs,(P.every W).mp hb,(P.every W).mp ha,(P.every W).mp hg,hd] with x hs hb ha hg hd
  let c := b ε 0 x
  have hD' : L.Drifting (P.a x) c R₀ W D := by
    refine ⟨by linarith,fun u hu i hi => ?_,fun z hz => hs _ (P.strip_of_window W hR hz),
      fun z hz i hi => (hb _ (P.strip_of_window W hR hz) i hi).1,
      fun z hz i hi => (hb _ (P.strip_of_window W hR hz) i hi).2.1⟩
    have h : (u:ℂ) ∈ P.strip W x := ⟨by simpa using (show -B ≤ u by linarith),by simp;linarith⟩
    exact (hg u h i hi).comp_of_eq ((ha u h 0).1) rfl
  refine ⟨hD',fun i z hz => ?_⟩
  have h := (hd i _ hD' _ hz.1 _ hz.2).1
  rw [point_re_im] at h
  obtain he|⟨j,hj,hj',he⟩ := L.biggest_cases i (fun j => ‖dbar (c j) z‖)
  · exact he.trans_le (mul_nonneg hD (by positivity))
  exact he.trans_le (hb _ (P.strip_of_window W hR h) j hj').2.2

omit hR hw in
lemma seam_rule {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/5)) :
    ∀ᶠ x in μ,∀ u i,L.realPath (P.a x.1) (b ε u x.1) i =ᶠ[𝓝 x.2.re] L.realPath (P.a x.1) (b' x.1) i := by
  filter_upwards [P.axis W H hr he] with x hx u i
  filter_upwards [(hx u).2] with t ht
  exact congrArg re (L.path_eq_at (fun j _ => congrArg (bg j) ht) i)

omit hR hw in
lemma original_zone {q : ℝ} (hq : 2 ≤ q) (hp : q < p) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ᶠ x in μ,∀ i,x.2 ∈ L.targetZone (P.a x.1) (b ε 0 x.1) A B q i →
      x.2 ∈ L.targetZone (P.a x.1) (b' x.1) A B p i := by
  filter_upwards [P.master_sample W H hr] with ε hh
  obtain ⟨S⟩ := hh.1.attains H.analytic H.conj_bg
  refine eventually_all.mpr fun i => ?_
  let K := {x : β × ℂ | x.2 ∈ L.targetZone (P.a x.1) (b ε 0 x.1) A B q i}
  have he : Tendsto id (μ ⊓ 𝓟 K) μ := tendsto_id.mono_left inf_le_left
  have hz : ∀ᶠ x in μ ⊓ 𝓟 K,(Y ε 0).place x ∈ L.targetZone (P.a x.1) (b ε 0 x.1) A B q i := by
    rw [stage_place];exact le_principal_iff.mp inf_le_right
  have ht := (hh.2.symm.reindex he).zone (S.reindex he) (H.fixed.pos.le.trans H.enough) hq hp
    (by linarith [hr.room] : q ≤ (d:ℝ)) hz
  refine eventually_inf_principal.mp (ht.mono fun x ht => ?_)
  have he : (X).place x ∈ L.targetZone (P.a x.1) (b' x.1) A B p i := ht.1
  rwa [original_place] at he

end Pilot
end Hilbert16.Flags.Layout

