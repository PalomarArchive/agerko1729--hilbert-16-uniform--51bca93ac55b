module

public import Hilbert16.Insertion.ClearedStart
public import Hilbert16.Insertion.SlotTower

@[expose] public section

/-! Exact chart maps preserve the recorded algebra at every
floor seeing the inherited floor. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags
variable {D E : Chart} {L U : HitFloor} {g : E.box.X × E.box.Y → D.box.X × D.box.Y}

structure ReadsDivisors (D E : Chart) (g : E.box.X × E.box.Y → D.box.X × D.box.Y) (σ : ℕ → ℕ) : Prop where
  inc : StrictMono σ
  hits : ∀ᶠ i in atTop, g (E.box.atHit i) = D.box.atHit (σ i)
  goes : Tendsto g E.box.ranges D.box.ranges
  nearby : Tendsto g E.box.nearby D.box.nearby
  joint : ∀ a, JointFactor E (D.W.monomial a ∘ g)

namespace ReadsDivisors
variable {σ : ℕ → ℕ} (h : ReadsDivisors D E g σ) {K : GraphRules}
  {f : D.Scalar} {X : Type} {R : Subring (X → ℝ)} {p : D.box.X × D.box.Y → X}
include h

theorem pull (hd : Divisor D L f) (hv : U.Visible (L.r ∘ σ)) :
    Divisor E U (f ∘ g) := by
  refine ⟨hd.joint.pull h.goes h.joint,?_,h.nearby.eventually hd.nonzero⟩
  exact ((hd.visible.pull h.inc.tendsto_atTop).transfer hv).congr (h.hits.mono fun _ he => congrArg f he.symm)

theorem preserves (hv : U.Visible (L.r ∘ σ)) :
    Cleared.Preserves R D E L U p g := fun _ _ hd => h.pull hd hv

omit h

theorem change {r : D.box.Change E.box} (hc : ∀ a, JointFactor E (D.W.monomial a ∘ r.map)) (ht : Conditioned r L) :
    ReadsDivisors D E r.map r.σ :=
  ⟨r.inc,r.hit,ht.goes,Box.nearby_map ht.goes (ht.analytic.mono fun _ h => h.continuousAt),hc⟩

end ReadsDivisors

theorem Slots.Transport.reads {α β : Type} {F : System α} {M : System β} {K : GraphRules}
    {S : Slots F M} {V} {I : F.Copy} {B : Box} {G : StateGraph I.sys B} {p}
    (P : S.Transport K V G p) : ReadsDivisors G.chart P.H.chart P.proj.old P.σ :=
  ⟨P.inc,Eventually.of_forall P.previous,P.proj.goes,
    Box.nearby_map P.proj.goes (Eventually.of_forall fun _ => P.proj.old.continuous.continuousAt),
    fun a => by
      obtain ⟨b,hb⟩ := P.proj.mono a
      change JointFactor P.H.chart (G.W.monomial a ∘ P.proj.old)
      rw [hb]
      exact JointFactor.weight _⟩

end Hilbert16.Insertion
