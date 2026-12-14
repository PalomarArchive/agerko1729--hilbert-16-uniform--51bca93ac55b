module

public import Hilbert16.Flags.Variations.ArrivalSource
public import Hilbert16.Flags.Variations.TriplePair

@[expose] public section

/-! Fixed forward rays and moving samples admit a common
description using the independent targets. -/

noncomputable section
open Function Filter Set Topology 
namespace Hilbert16.Flags.RealProfile
open Transfer Complexify Layout Layout.Deck
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m e : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {y : ι→ℝ}
  {M A B U p : ℝ} {d k r : ℕ} {P : Profile n ι} {W : Set α} {g : α→ℂ×(ι→ℂ)→ι→ℂ}
local notation "Y" => (ι→ℂ)
local notation "X" => Point n (ι→ℂ)
local notation "b" => (P.ordinary L bg)
attribute [local irreducible] sampleBorder Moving.points
variable [l.NeBot] (ho : P.OrdinaryReady (lift y))
variable {t : PanelGate l}
local notation "𝕋" => (rawTriple L bg y P g b)
local notation "𝒟" => (GateRegister.samples (rawGate L bg y P g b) t)
local notation "ℱ" => (GateRegister.individuals (rawGate L bg y P g b) t)
local notation "𝒲" => (GateTriple.groups 𝕋 t)
include ho

theorem deck_sourced (hg : ∀ B,Carrier L B y bg P g y) (hr : ∀ A B p d,d≤t.restore A B p d)
    {F : SampleSet L bg y} (h : F∈𝒟) {s : Filter (F.β × ℂ)}
    (hs : ∀ η>0,s ≤ F.D.overlap bg F.B i F.A F.p η) (hl : Tendsto (height i ∘ F.D.raw bg i) s atTop) :
    P.SourcedAt L bg y t i (F.D.raw bg i) (F.D.previous bg F.base i)
      (fun x => (F.D.a x.1,x.2)) s := by
  obtain ⟨k,h,hk⟩ := h
  change Generates L bg y P g b k F at h
  obtain ⟨H⟩ := h.arrives (hg F.B) ((hr ..).trans hk.2.2)
  exact ⟨F.A,F.B,F.p,F.d,k,F.H.low,hk,H.source ho (t.large ..) hs hl⟩

theorem fixed_sourced {F : TestPath.FixedSet L bg y} (h : F∈ℱ) (i : Fin (n+1)) :
    P.SourcedAt L bg y t i (F.inputs (i.val+1)) (F.inputs i.val) (fun x => (F.a,x.2)) (F.T.moving.flank i 0) := by
  obtain ⟨d,k,h,hk,ha⟩ := h
  change GeneratesRay L bg y P g b k F at h
  obtain ⟨H⟩ := h.arrives
  exact ⟨F.A,F.B,F.U,d,k,F.hU,hk,H.source ho ha (.of_forall fun _ => rfl) F.hc F.hA F.hU (F.hv i) h.2.1.2⟩

theorem group_sourced {F : L.RaySet bg y} (h : F∈𝒲) (i : Fin (n+1)) :
    P.SourcedAt L bg y t i (F.X (i.val+1)) (F.X i.val) (fun x => (F.a,x.2)) (F.T.flank i 0) := by
  obtain ⟨F,d,k,v,h,hk,ha,_,rfl⟩ := h
  change GeneratesBatch L bg y P g b d k F at h
  obtain ⟨H⟩ := h.arrives v
  let G := F.delay v
  exact ⟨F.A,F.B,F.U,d,k,G.hU,hk,H.source ho ha G.same G.hc G.hA G.hU (G.tests.trial i) (h.2.1.delay v)⟩

end Hilbert16.Flags.RealProfile
