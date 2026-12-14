module

public import Hilbert16.Insertion.Extension

@[expose] public section

/-!
# The enlarged chart covers every independent real tuple

This is stronger than a local inverse. It allows a new
sequence of anchors to be chosen after restricting to a
centre, even at scales very sensitive to the ordinary state.
-/

noncomputable section
open Filter Function Set Topology
open scoped Classical
namespace Hilbert16.Insertion
open Flags

variable {α : Type}

def System.Total (D : System α) := ∀ p, ∃ a ∈ active D.f, read D.f a = p

theorem System.total_start {ι : Type} [Fintype ι] {a : ℕ → ι → ℝ} (C : Elimination.Flagged a) :
    (start C).Total := fun p => ⟨C.back p,C.back_mem p,C.coords_back p⟩

theorem System.equal (D : System α) {z : α → ℝ} {u v} (h : Represents D.f z u)
    (hv : Represents D.f z v) : u = v :=
  D.full.unique h.1 hv.1 (fun a ha => (h.2 a ha).trans (hv.2 a ha).symm)

theorem System.positive (D : System α) {z : α → ℝ} {u} (h : Represents D.f z u) (hz : z ∈ D.f.dependent)
    (p : Space D.f) : 0 < u p := by
  obtain ⟨j,hj⟩ := D.M.index.surjective ⟨z,D.M.valid.dep hz⟩
  have he : D.M.scale j = z := congrArg Subtype.val hj
  have hd : D.M.dep j := by change D.M.scale j ∈ _; rwa [he]
  rw [D.equal h (he ▸ D.spec j),D.dependent hd]
  exact Real.exp_pos _

namespace Extension
variable {D : System α} {w : ℕ → ℝ} (T : Extension D w) (p : Space T.E.f) (b : α × ℝ)

private def consistent : Submodule ℝ (α × ℝ → ℝ) where
  carrier := {z | ∃ u, Represents T.E.f z u ∧ u p = z b}
  zero_mem' := ⟨0,⟨fun _ => analyticAt_const,fun _ _ => rfl⟩,rfl⟩
  add_mem' := by
    rintro _ _ ⟨u,⟨hu,he⟩,ha⟩ ⟨v,⟨hv,hg⟩,hb⟩
    exact ⟨u+v,⟨fun z => (hu _).add (hv _),fun a h => congrArg₂ (·+·) (he a h) (hg a h)⟩,
      congrArg₂ (·+·) ha hb⟩
  smul_mem' := by
    rintro t _ ⟨u,⟨hu,he⟩,ha⟩
    exact ⟨t • u,⟨fun z => (hu z).const_smul,fun a h => congrArg (t • ·) (he a h)⟩,congrArg (t • ·) ha⟩

theorem recover_all (hb : b.1 ∈ active D.f) (he : before D.f b = T.back p) :
    b ∈ active T.E.f ∧ read T.E.f b = p := by
  have h₁ : read D.f b.1 = T.old p := congrArg Prod.fst he
  have h₂ : b.2 = T.logWidth p := congrArg Prod.snd he
  have hh : ∀ z ∈ T.E.f.nodes, z ∈ T.consistent p b := by
    refine T.add.forward _ ?_ ⟨T.logWidth,T.add.log_spec T.E.M.valid,h₂.symm⟩ ?_
    · intro z hz
      rw [nodes] at hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hz
      obtain ⟨u,hu,hv⟩ := representatives D.M.valid (Submodule.subset_span hx)
      exact ⟨u ∘ T.old,⟨fun y => (hu _).comp (T.old.analyticAt y),fun a ha => hv _ (T.add.active_fst ha)⟩,
        (congrArg u h₁.symm).trans (hv _ hb)⟩
    rintro z hz ⟨u,hu,he⟩
    exact ⟨Real.log ∘ u,⟨fun q => (analyticAt_log (T.E.positive hu hz q)).comp (hu.1 q),
      fun a ha => congrArg Real.log (hu.2 a ha)⟩,congrArg Real.log he⟩
  refine ⟨?_,Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩
  · intro z hz
    obtain ⟨u,hu,he⟩ := hh z (Finset.mem_union_left _ (T.E.M.valid.dep hz))
    exact he ▸ T.E.positive hu hz p
  · obtain ⟨u,hu,he⟩ := hh i.val (Finset.mem_union_left _ (Finset.mem_sdiff.mp i.2).1)
    have ht := T.E.equal hu ⟨(freeCoord T.E.f i).analyticAt,fun _ _ => rfl⟩
    exact he.symm.trans (congrFun ht p)
  obtain ⟨u,hu,he⟩ := hh i.val (Finset.mem_union_right _ i.2)
  have ht := T.E.equal hu ⟨(ordinary T.E.f i).analyticAt,fun _ _ => rfl⟩
  exact he.symm.trans (congrFun ht p)

theorem total (h : D.Total) : T.E.Total := by
  intro q
  obtain ⟨a,ha,hx⟩ := h (T.old q)
  let z := (a,T.logWidth q)
  exact ⟨z,T.recover_all q z ha (Prod.ext hx rfl)⟩

end Extension
end Hilbert16.Insertion
