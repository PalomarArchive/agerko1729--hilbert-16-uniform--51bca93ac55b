module

public import Hilbert16.Interior.LinkArg
public import Hilbert16.Interior.LinkSignal
public import Hilbert16.Flags.DisplacedAssign

@[expose] public section

/-! # Decoding a bounded complex transfer on the displaced flag -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Links
open Elimination Insertion Flags Flags.Layout Flags.Complexify Transfer

theorem pair_value {α : Type} {Y Z : Type} {l : Filter α} {f : Flags.Frame α} {m : ℕ}
    {L : Layout f l m} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
    [IsScalarTower ℝ ℂ Y] [ProperSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    {y : Y}
    {F : Transfer.Point m Y → ℂ} {g : Y → ℂ} {k : Y → Z} {U : Z × ℂ → ℂ}
    (h : L.UniformAction y F g) (hk : AnalyticAt ℂ k y) (hu : AnalyticAt ℂ U (k y,g y)) :
    L.UniformAction y (fun x => U (k x.2,F x)) (fun t => U (k t,g t)) := by
  have hv : AnalyticAt ℂ (fun t : Y × ℂ => U (k t.1,t.2)) (y,g y) :=
    hu.comp_of_eq ((hk.comp_of_eq analyticAt_fst rfl).prod analyticAt_snd) rfl
  have hj : L.UniformMap y F g := UniformAction.toMap h
  have hk' : L.UniformAction (y,g y) ((fun t => U (k t.1,t.2)) ∘ Prod.snd) (fun t => U (k t.1,t.2)) :=
    UniformAction.ordinary hv
  intro β l' _ f' n' H R hR X _ _ _ _ _ c x hc
  exact hj.assign rfl hk' R hR hc

variable {n : ℕ} {z : ℕ → Fin n → ℝ} {C : Flagged z}
  {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] [NormedSpace ℝ Z] [IsScalarTower ℝ ℂ Z] [CompleteSpace Z]
  {q : (Fin n → ℝ) →L[ℝ] X} {k : X →L[ℝ] Y} {D : RealForm Y Z} (A : Key C q k D)
  {f : X → ℝ} {U : Y × ℝ → ℝ} {S : Set (Y × ℝ)}
  {F : FramePoint C X → ℂ} {g : Ordinary C X → ℂ}

include A in
theorem Key.decode (h : C.layout.UniformAction (center C X) F g)
    (hc : IsClosed S) (ha : AnalyticOnNhd ℝ U S)
    (he : ∀ᶠ u in near C X, let x := arg C q u
      ∃ t : ℝ, (k x,t) ∈ S ∧ F (eval C u.1 u.2) = t ∧ AnalyticAt ℝ f x ∧ f x = U (k x,t)) :
    Displaced C q f := by
  have : C.box.nearby.NeBot := (C.box.hits.mono_right C.box.ranges_le_nearby).neBot
  let b := g (center C X)
  let R := fun u : Env C X => F (eval C u.1 u.2)
  have hr : Tendsto R (near C X) (𝓝 b) := (h.displaced tag_hol).germ.limit.comp (environment C)
  have ht := (Complex.continuous_re.tendsto _).comp hr
  have hb : (b.re:ℂ) = b := tendsto_nhds_unique
    (((Complex.continuous_ofReal.tendsto _).comp ht).congr' (he.mono fun u ⟨t,_,ht,_⟩ => by
      change (↑(R u).re:ℂ) = R u
      rw [show R u = t from ht,Complex.ofReal_re])) hr
  have hs : (A.value,b.re) ∈ S := hc.mem_of_tendsto (A.limit.prodMk_nhds ht) (by
    filter_upwards [he] with u hu
    obtain ⟨t,h₁,h₂,_⟩ := hu
    change (k (arg C q u),(R u).re) ∈ S
    rwa [show R u = t from h₂,Complex.ofReal_re])
  let T := D.prod RealForm.scalar
  have hu := (T.extended (ha _ hs)).1
  change AnalyticAt ℂ _ (D.toC A.value,(b.re:ℂ)) at hu
  rw [← A.starts,hb] at hu
  refine ⟨_,_,pair_value h A.hol hu,?_⟩
  filter_upwards [nested_eventual he] with w hw
  filter_upwards [hw] with v hu
  let u := (w,v)
  obtain ⟨t,hS,he,hf,hU⟩ := hu
  refine ⟨hf,?_⟩
  change T.extension U (A.map (eval C u.1 u.2).2,F (eval C u.1 u.2)) = ↑(f (arg C q u))
  rw [A.same,he,hU]
  exact (T.extended (ha _ hS)).2

theorem Key.one {J : Set Z} {E : ℂ × Z → ℂ} (hs : Signal J E) (v : X →L[ℝ] ℝ)
    (H : Bridge.Clock C (v ∘ q ∘ C.back)) (hj : J ∈ 𝓝 (D.toC A.value))
    (hc : IsClosed S) (ha : AnalyticOnNhd ℝ U S)
    (he : ∀ᶠ u in near C X, let x := arg C q u
      ∃ t : ℝ, (k x,t) ∈ S ∧ E (↑(v x),D.toC (k x)) = t ∧ AnalyticAt ℝ f x ∧ f x = U (k x,t)) :
    Displaced C q f := by
  obtain ⟨g,hg⟩ := hs.strong H v A.hol (A.starts.symm ▸ hj)
  refine A.decode hg hc ha (he.mono fun u hu => ?_)
  dsimp only
  rw [A.same,action_eq]
  simpa only [arg,map_add,Function.comp_apply] using hu

end Hilbert16.Interior.Links
