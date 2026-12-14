module

public import Hilbert16.Interior.LinkPacket

@[expose] public section

/-! # Analytic maps and one-rate transfers evaluated on a vector of stages -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Links
open Elimination Insertion Flags Flags.Layout Flags.Complexify Transfer
variable {n : ℕ} {z : ℕ → Fin n → ℝ} {C : Flagged z}
  {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] [NormedSpace ℝ Z] [IsScalarTower ℝ ℂ Z] [FiniteDimensional ℂ Z]
  {q : (Fin n → ℝ) →L[ℝ] X} {D : RealForm Y Z} {f : X → Y} {s : X → ℝ} {S : Set Y}

omit [FiniteDimensional ℝ Y] in
theorem Packet.center (h : Packet C q D f) (hc : IsClosed S) (he : ∀ᶠ u in near C X, f (arg C q u) ∈ S) :
    ∃ F : FramePoint C X → Z, ∃ g : Ordinary C X → Z, ∃ b ∈ S,
      C.layout.UniformMap (Links.center C X) F g ∧ g (Links.center C X) = D.toC b ∧
      (∀ᶠ u in near C X, F (eval C u.1 u.2) = D.toC (f (arg C q u))) ∧
      Tendsto (f ∘ arg C q) (near C X) (𝓝 b) := by
  have : C.box.nearby.NeBot := (C.box.hits.mono_right C.box.ranges_le_nearby).neBot
  obtain ⟨F,g,h,hh⟩ := h
  have hr := ((h.displaced tag_hol).germ.limit.comp (environment C)).congr' hh
  let b := D.re (g (Links.center C X))
  have hv : Tendsto (f ∘ arg C q) (near C X) (𝓝 b) :=
    ((D.re.continuous.tendsto _).comp hr).congr' (Eventually.of_forall fun _ => D.left _)
  exact ⟨F,g,b,hc.mem_of_tendsto hv he,h,tendsto_nhds_unique hr ((D.toC.continuous.tendsto _).comp hv),hh,hv⟩

theorem Packet.eval {U : Y → ℝ} (h : Packet C q D f) (hc : IsClosed S) (ha : AnalyticOnNhd ℝ U S)
    (he : ∀ᶠ u in near C X, f (arg C q u) ∈ S) : Step C q (U ∘ f) := by
  obtain ⟨F,g,b,hb,hg,hc,hF,_⟩ := h.center hc he
  have : CompleteSpace Z := FiniteDimensional.complete ℂ Z
  have ha' : AnalyticAt ℂ (fun w : Ordinary C X × Z => D.extension U w.2) (Links.center C X,D.toC b) :=
    ((D.extended (ha b hb)).1).comp_of_eq analyticAt_snd rfl
  let k := fun w : Ordinary C X × Z => D.extension U w.2
  have h' : C.layout.UniformAction (Links.center C X,D.toC b) (k ∘ Prod.snd) k :=
    Flags.Layout.UniformAction.ordinary ha'
  refine ⟨(k ∘ Prod.snd) ∘ insertArg F,k ∘ graphArg g,hg.assign hc h',?_⟩
  filter_upwards [he,hF] with u hu hf
  change D.extension U (F (Links.eval C u.1 u.2)) = _
  rw [hf]
  exact (D.extended (ha _ hu)).2

theorem Packet.map {U : Y → ℝ} (h : Packet C q D f) (ha : ∀ y, AnalyticAt ℝ U y) : Step C q (U ∘ f) :=
  h.eval isClosed_univ (fun y _ => ha y) (.of_forall fun _ => mem_univ _)

theorem Step.mul {t : X → ℝ} (h : Step C q s) (ht : Step C q t) : Step C q (fun x => s x*t x) :=
  (h.packet.prod ht.packet).map (U := fun w : ℝ × ℝ => w.1*w.2) (fun _ => analyticAt_fst.mul analyticAt_snd)

omit [FiniteDimensional ℝ Y] in
theorem Packet.signal (h : Packet C q D f) (v : X →L[ℝ] ℝ) (H : Bridge.Clock C (v ∘ q ∘ C.back))
    {J : Set Z} {E : ℂ × Z → ℂ} (hs : Signal J E) (hc : IsClosed S) (hj : ∀ y ∈ S, J ∈ 𝓝 (D.toC y))
    (he : ∀ᶠ u in near C X, let x := arg C q u
      f x ∈ S ∧ E (↑(v x),D.toC (f x)) = s x) : Step C q s := by
  obtain ⟨F,g,b,hb,hg,hc,hF,_⟩ := h.center hc (he.mono fun _ h => h.1)
  have : CompleteSpace Z := FiniteDimensional.complete ℂ Z
  obtain ⟨l,ha⟩ := hs.feedMap H v hg (k := Prod.snd) analyticAt_snd (hc.symm ▸ hj b hb)
  refine ⟨_,_,ha,?_⟩
  filter_upwards [he,hF] with u he hF
  rw [action_eq,hF]
  simpa only [arg,map_add,comp_apply] using he.2

end Hilbert16.Interior.Links
