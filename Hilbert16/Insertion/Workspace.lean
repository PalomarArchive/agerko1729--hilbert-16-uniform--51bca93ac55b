module

public import Hilbert16.Insertion.RawTerm
public import Hilbert16.Insertion.Program

@[expose] public section

/-! Common independent inputs before the triangular solves.
The calling ordinary state is followed by the ordinary width
slots and a finite-dimensional space of bounded parameters. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags
variable {K : GraphRules} {α : Type} (B : Vertex K) (D : System α)

structure Workspace where
  slots : Slots B.system D
  widths : Set (Space D.f → ℝ)
  tower : SlotTower slots widths
  P : Type
  [grp : NormedAddCommGroup P]
  [space : NormedSpace ℝ P]
  [dim : FiniteDimensional ℝ P]

attribute [instance] Workspace.grp Workspace.space Workspace.dim

namespace Workspace
variable {B D} (W : Workspace B D)

abbrev Ord := B.box.Y × W.slots.V × W.P
abbrev Inputs := X D.f × W.Ord

def project := B.graph.free.symm.toContinuousLinearMap.comp W.slots.first

def original : W.Inputs →L[ℝ] B.points := W.project.prodMap (ContinuousLinearMap.fst ℝ _ _)

def state (q : W.Inputs) := W.slots.split.symm (B.graph.state (W.original q),q.2.2.1)

def physical (q : W.Inputs) : Space D.f := (q.1,W.state q)

theorem square (q : W.Inputs) : W.slots.old (W.physical q) = B.graph.push (W.original q) :=
  Prod.ext (B.graph.free.apply_symm_apply _).symm (congrArg Prod.fst (W.slots.split.apply_symm_apply _))

def free := D.box.drift ⊓ comap W.project B.box.free
def ranges (c : W.slots.V × W.P) := W.free ×ˢ 𝓝 (B.box.b,c)

theorem goes (c) : Tendsto W.original (W.ranges c) B.box.ranges :=
  ((tendsto_comap.mono_left inf_le_right).comp tendsto_fst).prodMk ((continuous_fst.tendsto _).comp tendsto_snd)

def base (c : W.slots.V × W.P) := W.slots.split.symm (B.graph.c,c.1)

theorem approach (c) : Tendsto W.physical (W.ranges c) (D.box.drift ×ˢ 𝓝 (W.base c)) :=
  (tendsto_fst.mono_right inf_le_left).prodMk ((W.slots.split.symm.continuous.tendsto _).comp
    ((B.graph.target.comp (W.goes c)).prodMk_nhds (((continuous_fst.comp continuous_snd).tendsto _).comp tendsto_snd)))

def inputs (S : B.fields) : Set (W.Inputs → ℝ) :=
  pulled S W.original ∪ range (fun a : W.Ord →L[ℝ] ℝ => a ∘ Prod.snd) ∪
    pulled W.widths W.physical ∪ (fun a => D.W.monomial a ∘ W.physical) '' Ici 0

abbrev ring (S : B.fields) := RawTerm.ring (W.inputs S)

theorem state_core (h : Core B.box.ranges B.graph.state) (c) : Core (W.ranges c) W.state := by
  let s : W.Inputs →L[ℝ] W.slots.V := (ContinuousLinearMap.fst ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  have hs : Tendsto s (W.ranges c) (𝓝 c.1) := ((continuous_fst.comp continuous_snd).tendsto _).comp tendsto_snd
  exact ((h.pre W.original (W.goes c)).pair (Core.clm s hs)).map W.slots.split.symm.toContinuousLinearMap

theorem along (h : Core B.box.ranges B.graph.state) (c) {u : Space D.f → ℝ}
    (hu : Core (D.box.drift ×ˢ 𝓝 (W.base c)) u) : Core (W.ranges c) (u ∘ W.physical) := by
  let A : W.Inputs →L[ℝ] Space D.f := (ContinuousLinearMap.inl ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)
  let F := (ContinuousLinearMap.inr ℝ (X D.f) (Y D.f)) ∘ W.state
  have he : W.physical = fun q => A q + F q := funext fun q => Prod.ext (add_zero _).symm (zero_add _).symm
  have ht := W.approach c
  rw [he] at ht ⊢
  exact hu.along A ((W.state_core h c).map _) ht

theorem core {S : B.fields} (h : Core B.box.ranges B.graph.state) (hs : ∀ f ∈ S, Core B.box.ranges f)
    (c) : ∀ f ∈ W.inputs S, Core (W.ranges c) f := by
  rintro f (((⟨u,hu,rfl⟩|⟨u,rfl⟩)|⟨u,hu,rfl⟩)|⟨a,ha,rfl⟩)
  · exact (hs _ hu).pre W.original (W.goes c)
  · let p := u.comp (ContinuousLinearMap.snd ℝ (X D.f) W.Ord)
    have hp : Tendsto p (W.ranges c) (𝓝 (u (B.box.b,c))) := (u.continuous.tendsto _).comp tendsto_snd
    exact Core.clm p hp
  · exact W.along h c (W.tower.core _ hu _)
  exact W.along h c (D.thick_weight ha _)

end Workspace
end Hilbert16.Insertion
