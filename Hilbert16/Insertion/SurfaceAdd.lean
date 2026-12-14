module

public import Hilbert16.Insertion.Surface
public import Hilbert16.Insertion.VectorRecords

@[expose] public section

/-! The equations before an independent insertion lift by
a surjective projection. Their right inverse has zero component
in the newly inserted directions. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace View
variable {Z : Vertex K} {σ : ℕ → ℕ} {T : Y.fields} {A : Z.fields} {J N : HitFloor}
  {g : Y.points → X.points} {q : Z.points → Y.points}
  {u : View B S X L U} {v : View B S Y J T} {w : View B S Z N A}
  {hb : Core B.box.ranges B.graph.state} {hs : ∀ f ∈ S, Core B.box.ranges f}

namespace Surface
variable (s : u.Surface)

def extend (h : Project u v g) (ht : Tendsto g Y.box.ranges X.box.ranges)
    (i : u.W.Ord →L[ℝ] v.W.Ord) (hi : ∀ y, h.proj.drop (0,i y) = (0,y))
    (hz : ∀ y, u.recover y = 0 → v.recover (i y) = 0)
    (hd : Module.finrank ℝ v.W.Ord = Module.finrank ℝ Y.box.Y + Module.finrank ℝ s.E)
    (hb : Core B.box.ranges B.graph.state) (hs : ∀ f ∈ S, Core B.box.ranges f) : v.Surface where
  E := s.E
  dim := hd
  F := s.F ∘ h.proj.drop
  raw a := h.proj.raw S (s.raw a)
  core := Core.of_components (fun a => RawTerm.core (h.proj.raw S (s.raw a)) (v.W.core hb hs v.c))
  zero := (h.square.fun_comp s.F).trans (h.near.eventually s.zero)
  J z := i.comp (s.J (g z))
  tangent := by
    filter_upwards [h.square.filter_mono Y.box.ranges_le_nearby,ht.eventually s.tangent,
      (u.goes.comp ht).eventually s.core.analytic] with z he hr ha e
    change h.proj.drop (v.p z) = u.p (g z) at he
    obtain ⟨hr,hm⟩ := hr e
    refine ⟨hz _ hr,?_⟩
    have hp : DifferentiableAt ℝ s.F (h.proj.drop (v.p z)) := by rw [he]; exact ha.differentiableAt
    rw [fderiv_comp _ hp h.proj.drop.differentiableAt,h.proj.drop.fderiv,he]
    change fderiv ℝ s.F (u.p (g z)) (h.proj.drop (0,i (s.J (g z) e))) = _
    rw [hi]; exact hm
  cleared a e := h.clears (s.cleared (a.comp i) e)

def same {T : X.fields} (h : ∀ f ∈ T, Cleared (D := X.chart) (u.W.ring S) L u.p f) :
    Surface ({u with terms := h} : View B S X L T) :=
  ⟨s.E,s.dim,s.F,s.raw,s.core,s.zero,s.J,s.tangent,s.cleared⟩

def sub (σ : ℕ → ℕ) (hi : StrictMono σ) : (u.sub σ hi).Surface := by
  have hr := (Program.sub X L U σ hi).reads
  exact ⟨s.E,s.dim,s.F,s.raw,s.core,s.zero,s.J,s.tangent,
    fun a e => (s.cleared a e).pull hr.nearby (hr.preserves (L.pull hi.tendsto_atTop).visible_r)⟩

end Surface

end View
end Hilbert16.Insertion
