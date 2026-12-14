module

public import Hilbert16.Flags.Segment.Tested

@[expose] public section

/-! Separation, damping, and the subexponential cost of the
inverse imaginary height on a receding transition. -/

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

variable [l.NeBot] [m.NeBot] (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (hp : 2 ≤ p) (i : Fin (n+1)) (side : Bool)
include h ht hg hs hp

lemma TargetJets.sides (hj : J ∈ 𝓝 (lift y)) : Tendsto P.point (P.rim i p) (L.sideFilter bg J i) := by
  rintro s ⟨a,ha⟩
  obtain ⟨M,hM⟩ := L.exists_fixed
  obtain ⟨A,hA,hA'⟩ := (ha.and (eventually_ge_atTop M)).exists
  obtain ⟨_,T,_⟩ := h.fixedTest ht hg hs hM hA' hj a hp
  change ∀ᶠ x in P.rim i p,P.point x ∈ s
  filter_upwards [(T.rim i).eventually (hA T.family T.inputs),T.same_point.filter_mono (P.rim_le i p)]
    with x hx he using he ▸ hx

theorem TargetJets.overlap : Overlap L i P.point (P.border p i side) := by
  cases side
  · obtain ⟨M,hM⟩ := L.exists_fixed
    obtain ⟨_,T,_⟩ := h.fixedTest ht hg hs hM le_rfl univ_mem 0 hp
    have hh := (narrowOverlap i T.family T.line).pull (T.joint i)
    have he := T.same_point.filter_mono (P.joint_le i)
    refine ⟨fun j hj => (hh.large j hj).congr' (he.fun_comp _),fun j hj => ?_,fun j hj t ht => ?_,
      fun j s hd hu hl hs c => ?_⟩
    · exact (hh.lower j hj).congr' (he.fun_comp _) (he.fun_comp _)
    · filter_upwards [hh.slow j hj t ht,he] with x hx he
      change ‖coord j ((T.family.point T.line ∘ P.select) x)‖ ≤ Real.exp (-t * height i ((T.family.point T.line ∘ P.select) x)) at hx
      rw [he] at hx;exact hx
    filter_upwards [hh.cost j s hd hu hl hs c,he] with x hx he
    rwa [he] at hx
  exact (sideOverlap L i bg univ).pull (h.sides ht hg hs hp i univ_mem)

theorem TargetJets.border_height : Rate (P.border p i side) (height i ∘ P.point) 0 (fun x => |(P.place x).im|⁻¹) ∧
    ∀ᶠ x in P.border p i side,(P.place x).im ≠ 0 := by
  obtain ⟨M,hM⟩ := L.exists_fixed
  obtain ⟨_,T,_⟩ := h.fixedTest ht hg hs hM le_rfl univ_mem 0 hp
  have he := T.same_point.filter_mono (P.border_le p i side)
  have hb := (T.joins i side).2
  constructor
  · intro t ht
    filter_upwards [eventually_map.mp (borderHeight hb _ ht),he] with x hx he
    have ht := congrArg (height i) he
    change T.family.re i (P.select x) = height i (P.point x) at ht
    rw [ht] at hx; exact hx
  filter_upwards [eventually_map.mp (hb.height 1 one_pos)] with x hx he
  change 1 ≤ |(P.place x).im|^1 * _ at hx
  norm_num [he] at hx

end Hilbert16.Flags.Layout.TargetFamily
