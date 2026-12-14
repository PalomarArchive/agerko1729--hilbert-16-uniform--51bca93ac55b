module

public import Hilbert16.Flags.Intrinsic.Recipe

@[expose] public section

/-! Analytic envelope of the differential part of a raw ring.
Pullback of its generators is enough for pulling the entire
envelope. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Elimination.Box.GermRing
variable {B J : Box} (R : B.GermRing) {T : J.GermRing} {e : J.X × J.Y → B.X × B.Y}

def envelope : B.GermRing where
  ring :=
    { carrier := {f | ∀ S : B.GermRing,S.Operates → R.full ≤ S.ring → f ∈ S.ring}
      zero_mem' := fun S _ _ => S.ring.zero_mem
      one_mem' := fun S _ _ => S.ring.one_mem
      add_mem' := fun hu hv S ho h => S.ring.add_mem (hu S ho h) (hv S ho h)
      mul_mem' := fun hu hv S ho h => S.ring.mul_mem (hu S ho h) (hv S ho h)
      neg_mem' := fun hu S ho h => S.ring.neg_mem (hu S ho h) }
  germ hf he S ho h := S.germ (hf S ho h) he
  constants c S _ _ := S.constants c

lemma envelope_operates : R.envelope.Operates := by
  intro I _ H b s hf ht hs S ho h
  exact ho (fun i => hf i S ho h) ht hs

lemma full_envelope : R.full ≤ R.envelope.ring := fun _ hf _ _ h => h hf

variable {R} {f : B.Scalar}

theorem envelope_pull (ht : Tendsto e J.nearby B.nearby) (ho : T.Operates)
    (hp : ∀ f ∈ R.full,f ∘ e ∈ T.ring) (hf : f ∈ R.envelope.ring) : f ∘ e ∈ T.ring := by
  let S : B.GermRing :=
    { ring :=
        { carrier := {u | u ∘ e ∈ T.ring}
          zero_mem' := T.ring.zero_mem
          one_mem' := T.ring.one_mem
          add_mem' := fun hu hv => T.ring.add_mem hu hv
          mul_mem' := fun hu hv => T.ring.mul_mem hu hv
          neg_mem' := fun hu => T.ring.neg_mem hu }
      constants := T.constants
      germ := fun h he => T.germ h (he.comp_tendsto ht) }
  refine hf S ?_ hp
  intro I _ U b s hu hV hs
  exact ho (F:=U ∘ e) hu (hV.comp ht) hs

end Hilbert16.Elimination.Box.GermRing
