module

public import Hilbert16.Interior.BridgeDomain

@[expose] public section

/-! # Release of a graph rule and its independent endpoint function -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Bridge
open Dulac Assembly
variable {P Q Z : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {T : Set Atom}

theorem Written.flip {R : Rule P Z} (h : Written T R) : Written T (flipRule R) :=
  ⟨h.equations.comp (.linear (flipAll (P := P) (Z := Z))) (fun _ hx => hx),h.margins.pull (ha := (flipAll (P := P) (Z := Z)).analyticAt) (.linear (flipAll (P := P) (Z := Z)))⟩

structure Listed (T : Set Atom) (G : Graph P Z Q) : Prop where
  base : Margins G.base
  dom : Margins G.dom
  out : Formula G.base.U G.out
  value : Formula G.base.U G.value
  endpoint : Code T G.dom.U (Interior.endpoint G.field)

theorem Listed.anchored {G : Graph (P × Plane) Z Q} (h : Listed T G) : Listed T G.anchored := by
  have k (U : Set (P × Ends)) : Formula U anchor := (Code.first.pair Code.second.fst).pair Code.second
  exact ⟨h.base.pull (ha := analytic_anchor) (k _),h.dom,h.out.comp (k _) (fun _ hx => hx),
    h.value.comp (k _) (fun _ hx => hx),h.endpoint⟩

theorem Listed.written {G : Graph P Z Q} (h : Listed T G) : Written T G.rule := by
  have k (U : Set (P × Ends × Z)) : Formula U Graph.known := Code.first.pair Code.second.fst
  have r (U : Set (P × Ends × Z)) : Formula U (fun x => G.read x.2.2) := Code.second.snd.apply G.read
  have hx (u) (hu : u ∈ G.domain.U) := (mem_both _ _ _).mp hu
  have e := (h.value.comp (k G.domain.U) (fun u hu => (hx u hu).1)).widen (empty_subset T)
  have o := (h.out.comp (k G.domain.U) (fun u hu => (hx u hu).1)).widen (empty_subset T)
  have f := h.endpoint.comp ((r G.domain.U).widen (empty_subset T)) (fun u hu => (hx u hu).2)
  exact ⟨(Code.second.snd.sub e).pair (f.sub o),(h.base.pull (k _)).both (h.dom.pull (r _))⟩

structure Framed (D : Frame P) : Prop where
  region : Margins D.region
  t : Formula D.region.U D.t
  z : Formula D.region.U D.z

namespace Framed
variable {D : Frame P} (h : Framed D)

theorem start (U : Set (P × Ends)) : Formula U Frame.start := Code.first.pair Code.second.fst
theorem finish (U : Set (P × Ends)) : Formula U Frame.finish := Code.first.pair Code.second.snd

include h in
theorem times : Formula D.pair.U D.times :=
  Code.first.pair ((h.t.comp (start _) (fun _ hu => ((D.mem_pair _).mp hu).1)).pair
    (h.t.comp (finish _) (fun _ hu => ((D.mem_pair _).mp hu).2)))

include h in
theorem base : Margins D.base :=
  ((h.region.pull (start _)).both (h.region.pull (finish _))).restrict (h.times.snd.snd.sub h.times.snd.fst)

include h in
theorem graph (R : D.Transfer Q) (S : Slots Q Z) (hd : Margins R.dom)
    (hg : Formula (D.times '' D.base.U) R.coeff) (hf : Code T R.dom.U (Interior.endpoint R.F)) :
    Listed T (R.graph S) := by
  have ht := hg.comp (h.times.mono (show D.base.U ⊆ D.pair.U from inter_subset_left)) (mapsTo_image _ _)
  have hz := h.z.comp (start D.base.U) (fun _ hu => ((D.mem_pair _).mp hu.1).1)
  have hu := h.z.comp (finish D.base.U) (fun _ hu => ((D.mem_pair _).mp hu.1).2)
  exact ⟨h.base,hd,hu,(ht.pair hz).apply S.put,hf⟩

end Framed
end Hilbert16.Interior.Bridge
