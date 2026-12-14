module

public import Hilbert16.Flags.Variations.RecoveredPlace
public import Hilbert16.Flags.Segment.Master
public import Hilbert16.Flags.GapTargets
public import Hilbert16.Flags.PartDiscs
public import Hilbert16.Flags.Segment.Rate

@[expose] public section

/-! At one buffered side, the reciprocal angular height and
all visible coordinates grow subexponentially. -/

noncomputable section
open Filter Function Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response TrialSegment Spectrum Implicit
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {side : Bool} {y : ι→ℝ}
local notation "Y" => (ι→ℂ)
local notation "X" => Point n (ι→ℂ)
local notation "ℬ" => L.sampleBorder y bg i side
variable {M A B C p : ℝ} {d : ℕ}
  {P : L.TargetFamily m B («Y»:=ι→ℂ)} {Q : β → Gaussian.Request ι d}
  [l.NeBot] (hc : L.FreezeContext M y bg)
attribute [local irreducible] sampleBorder

variable {u v : β → Point n (ι→ℂ)} {r : Filter β}
local notation "𝓦" => (height i ∘ u)
structure SideGrowth (y : ι→ℝ) (i : Fin (n+1)) (u : β → X) (r : Filter β) : Prop where
  large : Tendsto (height i ∘ u) r atTop
  center : Tendsto (Prod.snd ∘ u) r (𝓝 (lift y))
  scales : ∀ j ≤ i,Rate r (height i ∘ u) 0 (coord j ∘ u)
  cost : Rate r (height i ∘ u) 0 (fun x => |(recoveredPlace (u x)).im|⁻¹)
  off : ∀ᶠ x in r,(recoveredPlace (u x)).im ≠ 0

omit [l.NeBot] [Fintype ι] in
lemma SideGrowth.congr (h : SideGrowth y i u r) (he : u =ᶠ[r] v) : SideGrowth y i v r := by
  refine ⟨h.large.congr' (he.fun_comp _),h.center.congr' (he.fun_comp _),fun j hj c h' => ?_,fun c h' => ?_,?_⟩
  · filter_upwards [h.scales j hj c h',he] with x hx he
    simpa only [comp_apply,he] using hx
  · filter_upwards [h.cost c h',he] with x hx he
    simpa only [comp_apply,he] using hx
  filter_upwards [h.off,he] with x hx he
  rwa [← he]

namespace TargetFamily
variable {K : Set (ι→ℂ)} {T : P.Tested bg univ K 0 A p p}
  (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m) (hA : M ≤ A) (hp : 2 ≤ p)
include hc h ht hA hp

lemma TargetJets.flank_growth [m.NeBot] (hr : r ≤ m) (hv : Tendsto P.select r (T.family.flank i 0)) :
    SideGrowth y i P.point r := by
  have he := T.same_point.filter_mono hr
  have hu := T.coordinateBudget (hc.fixed.pos.trans_le hA) hr (hv.mono_right (T.family.flank_le i 0))
  have h₀ := hu.large i le_rfl
  have hδ : r ≤ P.part A p i 1 := by
    refine le_inf hr (le_principal_iff.mpr ?_)
    have hz := hv.mono_right (T.family.flank_active i 0 ⟨one_pos,le_rfl⟩)
    filter_upwards [T.same.filter_mono hr,T.stage.filter_mono hr,P.lower.filter_mono hr,
      hz.eventually (T.family.here _ _)] with x hx ht hB hs
    have hv := (T.family.back _ _).le.trans ht
    have hh := (Matches.active T.family x hx.2.1 hv i ⟨one_pos,le_rfl⟩).mp hs.1
    rw [hx.1] at hh
    refine ⟨⟨⟨hB,hh.1.1.2⟩,hh.1.2⟩,fun j hj h => ?_⟩
    exact hh.2 j hj ⟨⟨hv,h.1.2⟩,h.2⟩
  have hP := (h.part_place hc ht hA hp i ⟨one_pos,le_rfl⟩).filter_mono hδ
  have hb := T.family.flank_border i 0
  refine ⟨h₀,(ht.target_limit.congr' h.target).mono_left hr,fun j hj a ha => ?_,fun a ha => ?_,?_⟩
  · have h' := hu.growth j hj (-a/2) (by linarith)
    exact h'.absorb h₀ (by linarith)
  · filter_upwards [hv.eventually (borderHeight hb a ha),he,hP] with x hx he hP
    have h' := congrArg (height i) he
    change T.family.re i (P.select x) = height i (P.point x) at h'
    rw [h'] at hx
    change ‖|(recoveredPlace (P.point x)).im|⁻¹‖ ≤ _
    rwa [hP]
  filter_upwards [hv.eventually (hb.height 1 one_pos),hP] with x hx he
  rw [he];intro hn
  change 1 ≤ |(P.place x).im|^1 * _ at hx
  norm_num [hn] at hx

lemma TargetJets.fence_growth (hr : r ≤ P.fence i p A) : SideGrowth y i P.point r := by
  have he := hr.trans (show P.fence i p A ≤ m from inf_le_left.trans inf_le_left)
  rcases m.eq_or_neBot with hm|hm
  · rw [bot_unique (he.trans_eq hm)]
    exact ⟨tendsto_bot,tendsto_bot,fun _ _ _ _ => by simp,fun _ _ => by simp,by simp⟩
  obtain ⟨_,T,_⟩ := h.fixedTest ht hc.analytic hc.symm hc.fixed hA univ_mem 0 hp
  apply h.flank_growth (T:=T) hc ht hA hp he
  rintro s ⟨ε,hε,hs⟩
  change ∀ᶠ x in r,P.select x ∈ s
  have hz : ∀ᶠ x in r,P.place x ∈ L.targetZone (P.anchor x) (P.background x) A B p i ∧
      ∀ j < i,0 ≤ height j (P.point x) := le_principal_iff.mp ((hr.trans inf_le_left).trans inf_le_right)
  have hh := (show Tendsto (P.margin i) r (𝓝 0) from tendsto_comap.mono_left (hr.trans inf_le_right))
  filter_upwards [T.same.filter_mono he,T.stage.filter_mono he,(T.family.every.mp hs).filter_mono he,
    hz,(T.margin i).filter_mono he,hh.eventually_lt_const hε] with x hx ht h hz hm he
  refine h _ ?_ ht (hm.trans_lt he)
  have hu := (T.family.back _ _).le.trans ht
  apply (hx.2.1.zone (T.family.D x) hu i).mpr
  rw [hx.1]
  exact ⟨⟨hu,hz.1.1.2⟩,hz.1.2⟩

lemma TargetJets.adjacent_growth (hi : i ≠ 0) (hr : ∀ δ>0,r ≤ P.overlap A p i δ) : SideGrowth y i P.point r := by
  have he := ((hr 1 one_pos).trans inf_le_left).trans part_le
  rcases m.eq_or_neBot with hm|hm
  · rw [bot_unique (he.trans_eq hm)]
    exact ⟨tendsto_bot,tendsto_bot,fun _ _ _ _ => by simp,fun _ _ => by simp,by simp⟩
  obtain ⟨_,T,_⟩ := h.fixedTest ht hc.analytic hc.symm hc.fixed hA univ_mem 0 hp
  apply h.flank_growth (T:=T) hc ht hA hp he
  rintro Z ⟨e,he,hZ⟩
  change ∀ᶠ x in r,P.select x ∈ Z
  let η := min 1 e
  have hη : η ∈ Ioc (0:ℝ) 1 := ⟨lt_min one_pos he,min_le_left ..⟩
  have h₁ := ((T.part i hη).mono_left ((hr η hη.1).trans inf_le_left)).mono_right (T.family.active_zone _ _ _)
  have h₂ := (T.part (prev i) hη).mono_left ((hr η hη.1).trans inf_le_right)
  filter_upwards [h₁.eventually hZ,h₁.eventually (T.family.here _ _),h₂.eventually (T.family.here _ _)] with x hx h₁ h₂
  apply hx
  refine (lt_of_not_ge fun hm => ?_).trans_le (min_le_right 1 e)
  exact h₂.1.2 i (prev_lt hi) (((T.family.D x).core_iff hη).mpr ⟨(T.family.D x).zone_sector _ h₁.1,hm⟩)

end TargetFamily
end Hilbert16.Flags.Layout



