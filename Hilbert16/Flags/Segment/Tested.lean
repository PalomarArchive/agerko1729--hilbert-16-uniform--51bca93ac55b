module

public import Hilbert16.Flags.Segment.Border

@[expose] public section

/-! Receding border points lift to genuine moving tests, on both
ends of each transition. -/

noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Response TrialSegment Implicit Gaussian Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {k : Filter γ}
  {f : Frame α} {n d : ℕ} {B A p C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β → Gaussian.Request ι d} {i j : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {P : L.TargetFamily m B (Y:=ι → ℂ)}
  {J K : Set (ι → ℂ)} {U : ℝ} {a : ℕ}

namespace Tested
variable (T : P.Tested bg J K a A U p) (i : Fin (n+1))
include T

lemma margin : ∀ᶠ x in m, (T.family.D x).margin i (P.place x) = P.margin i x := by
  filter_upwards [T.same,T.stage] with x hx ht
  have hu := (T.family.back _ _).le.trans ht
  unfold TestPath.margin TargetFamily.margin cosine
  rw [hx.2.1.rates (T.family.D x) hu,hx.2.1.path,hx.1]

lemma cuff (ε : ℝ) : Tendsto P.select (P.cuff i ε) (T.family.points a (T.family.collar i ε)) := by
  intro s hs
  refine eventually_inf_principal.mpr ?_
  filter_upwards [T.same,T.stage,T.family.every.mp hs] with x hx ht h hs
  refine h _ ?_ ht
  have hu := (T.family.back _ _).le.trans ht
  apply (hx.2.1.collar (T.family.D x) hu i ε).mpr
  rwa [hx.1]

lemma joint : Tendsto P.select (P.joint i) (T.family.narrow i a) := by
  intro s hs
  change ∀ᶠ ε in 𝓝[>] (0:ℝ),s ∈ T.family.points a (T.family.collar i ε) at hs
  change ∀ᶠ x in P.joint i,P.select x ∈ s
  exact eventually_bind.mpr (hs.mono fun ε hε => T.cuff i ε hε)

lemma rim : Tendsto P.select (P.rim i p) (T.family.flank i a) := by
  rintro s ⟨ε,he,h⟩
  change ∀ᶠ x in P.rim i p,P.select x ∈ s
  have hh := P.rim_le i p
  filter_upwards [T.same.filter_mono hh,T.stage.filter_mono hh,(T.family.every.mp h).filter_mono hh,
    P.rim_zone i p A,(T.margin i).filter_mono hh,(P.rim_margin i p).eventually_lt_const he] with x hx ht h hz hm he
  refine h _ ?_ ht (hm.trans_lt he)
  have hu := (T.family.back _ _).le.trans ht
  apply (hx.2.1.zone (T.family.D x) hu i).mpr
  rw [hx.1]
  exact ⟨⟨hu,hz.1.2⟩,hz.2⟩

variable [m.NeBot]

lemma joins (side : Bool) : T.family.AtJoin i (map P.select (P.border p i side)) ∧
    T.family.Border i (map P.select (P.border p i side)) := by
  have he : ∃ q,map P.select (P.border p i side) ≤ q ∧ T.family.AtJoin i q ∧ T.family.Border i q := by
    cases side
    · exact ⟨_,(T.joint i).mono_right (T.family.narrow_later i (Nat.zero_le _)),T.family.narrow_join i,narrowBorder i T.family⟩
    exact ⟨_,T.rim i,T.family.flank_atJoin i a,T.family.flank_border i a⟩
  obtain ⟨q,hq,hj,hb⟩ := he
  exact ⟨⟨fun _ hd => hq.trans (hj.upper _ hd),fun _ hd => hq.trans (hj.lower _ hd)⟩,
    hq.trans hb.annulus,hb.collar.filter_mono hq,fun hd => (hb.narrow hd).filter_mono hq⟩

lemma border_part (side : Bool) {δ : ℝ} (hd : δ ∈ Ioc (0:ℝ) 1) (hj : j = i ∨ j = prev i) :
    P.border p i side ≤ P.part A p j δ := by
  have hb := P.border_le p i side
  have hu : Tendsto P.select (P.border p i side) (T.family.points 0 (T.family.active j δ)) := by
    rcases hj with rfl|rfl
    · exact (T.joins _ side).1.upper _ hd
    exact (T.joins _ side).1.lower _ hd
  refine le_inf hb (le_principal_iff.mpr ?_)
  filter_upwards [T.same.filter_mono hb,T.stage.filter_mono hb,P.lower.filter_mono hb,
    hu.eventually (T.family.here _ _)] with x hx ht hB hs
  have hv := (T.family.back _ _).le.trans ht
  have hh := (Matches.active T.family x hx.2.1 hv j hd).mp hs.1
  rw [hx.1] at hh
  refine ⟨⟨⟨hB,hh.1.1.2⟩,hh.1.2⟩,fun j hj h => ?_⟩
  exact hh.2 j hj ⟨⟨hv,h.1.2⟩,h.2⟩

end Tested
end Hilbert16.Flags.Layout.TargetFamily
