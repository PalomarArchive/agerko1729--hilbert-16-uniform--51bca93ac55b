module

public import Hilbert16.Interior.LinkFeed

@[expose] public section

/-! # Composition of analytic one-rate stages along the real solution -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Links
open Elimination Insertion Flags Flags.Layout Flags.Complexify Transfer
variable {n : ℕ} {z : ℕ → Fin n → ℝ} {C : Flagged z}
  {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] [NormedSpace ℝ Z] [IsScalarTower ℝ ℂ Z] [CompleteSpace Z]
  {q : (Fin n → ℝ) →L[ℝ] X} {D : RealForm Y Z} {k : X → Y} {M : Ordinary C X → Z} {y : Y}
  {s t : X → ℝ} {E : ℂ × (Z × ℂ) → ℂ} {J : Set (Z × ℂ)} {S : Set (Y × ℝ)}

theorem Step.center (h : Step C q s) :
    ∃ F : FramePoint C X → ℂ, ∃ g : Ordinary C X → ℂ, ∃ b : ℝ,
      C.layout.UniformAction (Links.center C X) F g ∧ g (Links.center C X) = b ∧
      (∀ᶠ u in near C X, F (eval C u.1 u.2) = s (arg C q u)) ∧
      Tendsto (s ∘ arg C q) (near C X) (𝓝 b) := by
  have : C.box.nearby.NeBot := (C.box.hits.mono_right C.box.ranges_le_nearby).neBot
  obtain ⟨F,g,h,he⟩ := h
  have hr := ((h.displaced tag_hol).germ.limit.comp (environment C)).congr' he
  have hv : Tendsto (s ∘ arg C q) (near C X) (𝓝 (g (Links.center C X)).re) :=
    (Complex.continuous_re.tendsto _).comp hr
  exact ⟨F,g,_,h,tendsto_nhds_unique hr ((Complex.continuous_ofReal.tendsto _).comp hv),he,hv⟩

theorem Step.next (h : Step C q s) (v : X →L[ℝ] ℝ) (H : Bridge.Clock C (v ∘ q ∘ C.back))
    (hs : Signal J E) (hc : IsClosed S) (hj : ∀ u ∈ S, J ∈ 𝓝 ((D.prod RealForm.scalar).toC u))
    (hk : AnalyticAt ℂ M (Links.center C X)) (hy : M (Links.center C X) = D.toC y)
    (hl : Tendsto (k ∘ arg C q) (near C X) (𝓝 y))
    (he : ∀ᶠ u in near C X, let x := arg C q u
      M (eval C u.1 u.2).2 = D.toC (k x) ∧ (k x,s x) ∈ S ∧ E (↑(v x),D.toC (k x),↑(s x)) = t x) :
    Step C q t := by
  have : C.box.nearby.NeBot := (C.box.hits.mono_right C.box.ranges_le_nearby).neBot
  obtain ⟨F,g,b,hg,hb,hF,ht⟩ := h.center
  have hS : (y,b) ∈ S := hc.mem_of_tendsto (hl.prodMk_nhds ht) (he.mono fun _ h => h.2.1)
  let P := fun w : Ordinary C X × ℂ => (M w.1,w.2)
  have hP : AnalyticAt ℂ P (Links.center C X,g (Links.center C X)) :=
    (hk.comp_of_eq analyticAt_fst rfl).prod analyticAt_snd
  have hJ : J ∈ 𝓝 (P (Links.center C X,g (Links.center C X))) := by
    change J ∈ 𝓝 (M (Links.center C X),g (Links.center C X))
    rw [hy,hb]
    exact hj _ hS
  obtain ⟨l,ha⟩ := hs.feed H v hg hP hJ
  refine ⟨_,_,ha,?_⟩
  filter_upwards [he,hF] with u he hF
  change E (action H v (eval C u.1 u.2),M (eval C u.1 u.2).2,F (eval C u.1 u.2)) = _
  rw [action_eq,he.1,hF]
  simpa only [arg,map_add,comp_apply] using he.2.2

end Hilbert16.Interior.Links

