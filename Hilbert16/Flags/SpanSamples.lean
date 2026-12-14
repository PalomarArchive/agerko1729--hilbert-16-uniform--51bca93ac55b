module

public import Hilbert16.Flags.ZoneSpans

@[expose] public section

/-! Estimating any uncharged row at independent trials
from the derivatives of its outer field. -/

noncomputable section
open Function Filter Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer Gaussian DiscEstimate
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  (L : Layout f l n) {B C A U p : ℝ} (y : ι → ℝ) (bg : Fin (n+1) → (ι → ℂ) → ℂ)

namespace TargetFamily
variable {L y bg} {P : L.TargetFamily m B (Y := ι → ℂ)} {J K : Set (ι → ℂ)} {k : ℕ}

def part (P : L.TargetFamily m B (Y := ι → ℂ)) (A p : ℝ) (i : Fin (n+1)) (δ : ℝ) :=
  m ⊓ 𝓟 {x | P.place x ∈ L.targetActive (P.anchor x) (P.background x) A B p i δ}

lemma Tested.part (T : P.Tested bg J K k A U p) (i : Fin (n+1)) {δ : ℝ} (he : δ ∈ Ioc (0:ℝ) 1) :
    Tendsto P.select (P.part A p i δ) (T.family.points k (T.family.active i δ)) := by
  intro s hs
  refine eventually_inf_principal.mpr ?_
  filter_upwards [T.same,T.stage,T.family.every.mp hs] with x hx ht h hs
  refine h _ ?_ ht
  have hu := (T.family.back _ _).le.trans ht
  apply (Matches.active T.family x hx.2.1 hu i he).mpr
  rw [hx.1]
  refine ⟨⟨⟨hu,hs.1.1.2⟩,hs.1.2⟩,fun j hj h => ?_⟩
  exact hs.2 j hj ⟨⟨hs.1.1.1,h.1.2⟩,h.2⟩

variable [l.NeBot] [m.NeBot] {Q : β → Gaussian.Request ι d}

lemma TargetJets.fixedTest (h : P.TargetJets bg Q) (ht : Request.Receding Q y C m)
    (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
    (hs : ∀ᶠ w in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ w) = conj (bg i w))
    {M : ℝ} (hM : L.Fixed M) (hA : M ≤ A) (hj : J ∈ 𝓝 (lift y)) (k : ℕ) (hp : 2 ≤ p) :
    ∃ K,∃ T : P.Tested bg J K k A p p,T.line = fun z => (Q z.1).path y 1 0 z.2 := by
  obtain ⟨r,hr,hK⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hj
  obtain ⟨S,hS⟩ := h.attains_line ht hg hs (Metric.closedBall_mem_nhds _ hr)
  obtain ⟨T,hT⟩ := S.tested_fixed hM hA (isCompact_closedBall _ _) hK k ⟨hp,le_rfl⟩
  exact ⟨_,T,hT.trans hS⟩

end TargetFamily

def TestedSpans (A : ℝ) (D : Tree n (ι → ℂ) (n+1)) :=
  ∀ {β : Type} {m : Filter β} {d : ℕ} {B C p : ℝ}
    (P : L.TargetFamily m B (Y := ι → ℂ)) {Q : β → Gaussian.Request ι d},
    P.TargetJets bg Q → Request.Receding Q y C m → 2 ≤ p → ∀ i,∀ᶠ δ in 𝓝[>] (0:ℝ),
    ∀ N : ℕ,∀ ε > 0,∀ᶠ x in P.part A p i δ,TinySpan
      (L.onPath bg D.root (P.anchor x) ((Q x).path y 1 0)-D.centerValue ∘ (Q x).path y 1 0)
      (D.centerRow i (P.point x)-D.centerValue (P.ord x)) N ε (P.place x)


variable {L y bg} {D : Tree n (ι → ℂ) (n+1)}
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ w in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ w) = conj (bg i w))
include hg hs in
theorem SpanJets.tested [l.NeBot] (h : L.SpanJets bg (lift y) D) : ∀ᶠ A in atTop,L.TestedSpans y bg A D := by
  obtain ⟨J,hj,s,hh⟩ := h
  obtain ⟨M,hM⟩ := L.exists_fixed
  filter_upwards [hh,eventually_ge_atTop M] with A hh hA β m d B C p P Q hP ht hp i
  rcases m.eq_or_neBot with hm|hm
  · simp [TargetFamily.part,hm]
  obtain ⟨_,U,hU⟩ := hP.fixedTest ht hg hs hM hA hj (s+1) hp
  let T := U.family
  let φ := fun x => (Q x).path y 1 0
  let G := fun x : β × ℂ => (L.onPath bg D.root (P.anchor x.1) (φ x.1)-D.centerValue ∘ φ x.1) x.2
  have hg : T.eval U.line D.root - D.centerValue ∘ U.line =ᶠ[T.points 0 (T.core (Fin.last n) 1)] G := by
    have he := (T.core_zone (Fin.last n) 0 ⟨one_pos,le_rfl⟩).trans (T.zone_le (Fin.zero_le _) 0)
    filter_upwards [U.inputs.background.filter_mono he,(T.anchor _ _).eventually U.same] with x hb hu
    have hd : T.point U.line x = L.jointPoint bg (T.a x.1) (x.2,U.line x) :=
      Prod.ext (funext fun i => congrArg Complex.exp (L.jointPath_at hb i).symm) rfl
    change D.root (T.point U.line x)-D.centerValue (U.line x) = _
    rw [hd,hu.1,hU];rfl
  filter_upwards [hh T U.inputs i,TestPath.small_parameters one_pos] with δ hh hδ N ε he
  have hv := U.part i hδ
  have hd := (hh N ε he).filter_mono (T.later (Nat.le_succ s))
  filter_upwards [hv.eventually hd,hv.eventually (Moving.at_ray hg (by omega)),U.same_point.filter_mono inf_le_left]
    with x hx hr hu
  exact hx.congr hr (congrArg (fun t => D.centerRow i t-D.centerValue t.2) hu)

lemma LocalResolved.span_jets (h : L.LocalResolved bg (lift y) D) : L.SpanJets bg (lift y) D := by
  obtain ⟨J,hj,h⟩ := h
  obtain ⟨_,he⟩ := h.clean.first_zero h.signed.legal
  exact h.signed.span_jets he.cleared hj

end Hilbert16.Flags.Layout

