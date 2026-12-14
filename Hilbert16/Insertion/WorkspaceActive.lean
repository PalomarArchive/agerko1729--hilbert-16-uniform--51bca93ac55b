module

public import Hilbert16.Insertion.WorkspaceProgram

@[expose] public section

/-! Activation at new points converging in the working
filter and projecting to the prescribed hits. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Workspace
open Elimination Box Flags
variable {K : GraphRules} {B : Vertex K} {α : Type} {D : System α} (W : Workspace B D)
  (c : W.slots.V × W.P) (σ : ℕ → ℕ) (hs : StrictMono σ) (p : ℕ → W.Inputs)

structure Active where
  τ : ℕ → ℕ
  inc : StrictMono τ
  I : D.Copy
  box : Box
  G : StateGraph I.sys box
  good : K.good G
  free : box.X ≃L[ℝ] Insertion.X D.f
  ordinary : box.Y ≃L[ℝ] W.Ord
  hit : ∀ i, free.prodCongr ordinary (box.atHit i) = p (τ i)
  goes : Tendsto (free.prodCongr ordinary) box.ranges (W.ranges c)
  physical : ∀ z, W.physical (free.prodCongr ordinary z) = G.push z
  program : ∀ (L : HitFloor) (U : B.fields),
    (∀ u ∈ W.widths, (L.pull hs.tendsto_atTop).Visible (u ∘ W.physical ∘ p)) →
      Program K B L U (Vertex.of good) (pulled (W.inputs U) (free.prodCongr ordinary))
        (σ ∘ τ) (W.original ∘ free.prodCongr ordinary)

variable {σ p c}
theorem activate_all (w : K.WidthRules) (a : K.Parameters)
    (hx : Tendsto p atTop (W.ranges c)) (he : ∀ i, W.original (p i) = B.box.atHit (σ i)) :
    Nonempty (W.Active c σ hs p) := by
  have ht := (W.approach _).comp hx
  let G := B.graph.sub σ hs
  have hu := (B.sub σ hs).good
  obtain ⟨T,hT,hD⟩ := W.tower.transferable w (I := B.system.original) G hu _
    (D.in_vicinity ht).some (fun i => (W.square _).trans (congrArg B.graph.push (he i)))
  have hh : Tendsto (fun i => (p (T.σ i)).2.2.2) atTop (𝓝 c.2) :=
    (tendsto_snd.comp (hx.comp T.inc.tendsto_atTop)).snd_nhds.snd_nhds
  obtain ⟨A⟩ := AddParams.build a T.good hh
  refine ⟨T.σ,T.inc,T.J,A.box,A.H,A.good,A.free.trans T.H.free,W.stateEquiv T A,W.read_hit T A he,
    W.read_goes T A hx he (hD (G.inputs.mono_right B.system.box.thick.hx)),W.read_physical T A,?_⟩
  exact fun L U hv => W.read_program T A L U hT hv

theorem activate (w : K.WidthRules) (a : K.Parameters)
    (hx : Tendsto p atTop (W.ranges c)) (he : ∀ᶠ i in atTop, W.original (p i) = B.box.atHit (σ i)) :
    Nonempty (W.Active c σ hs p) := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp he
  let r := fun i => k+i
  have hr : StrictMono r := fun _ _ hi => Nat.add_lt_add_left hi k
  obtain ⟨P⟩ := W.activate_all (hs.comp hr) w a (hx.comp hr.tendsto_atTop) (fun i => hk _ (Nat.le_add_right k i))
  refine ⟨r ∘ P.τ,hr.comp P.inc,P.I,P.box,P.G,P.good,P.free,P.ordinary,P.hit,P.goes,P.physical,fun L U hv => ?_⟩
  exact P.program L U (fun u hu => (hv u hu).pull hr.tendsto_atTop)

end Hilbert16.Insertion.Workspace
