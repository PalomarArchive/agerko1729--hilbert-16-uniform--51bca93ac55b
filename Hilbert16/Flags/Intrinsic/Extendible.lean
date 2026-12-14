module

public import Hilbert16.Flags.Intrinsic.Tuple
public import Hilbert16.Flags.Intrinsic.Envelope

@[expose] public section

/-! Every member of the analytic envelope can be tested in a
single finite extension of the current raw ring. The extension
may depend on the field, without requiring a common expansion
for infinitely many substitutions. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph.Recipe
open Elimination Box.GermRing
variable {α : Type} {D : System α} {B : Box} (F : Recipe) (G : StateGraph D B)
  (R : B.GermRing)

def Reached (f : B.Scalar) :=
  ∀ S,F.valid G S → R.full ≤ S.full → ∃ T,F.valid G T ∧ S.full ≤ T.full ∧ f ∈ T.full

variable {F G R} {f g : B.Scalar}

lemma Reached.now (hf : f ∈ R.full) : F.Reached G R f := fun S hs h => ⟨S,hs,le_rfl,h hf⟩

lemma Reached.congr (hf : F.Reached G R f) (he : f =ᶠ[B.nearby] g) : F.Reached G R g := by
  intro S hs h
  obtain ⟨T,ht,hu,hf⟩ := hf S hs h
  exact ⟨T,ht,hu,Box.GermRing.congr hf he⟩

lemma Reached.neg (hf : F.Reached G R f) : F.Reached G R (-f) := by
  intro S hs h
  obtain ⟨T,ht,hu,hf⟩ := hf S hs h
  exact ⟨T,ht,hu,T.full.neg_mem hf⟩

lemma Reached.binary (hf : F.Reached G R f) (hg : F.Reached G R g) {u : B.Scalar}
    (h : ∀ S : B.GermRing, f ∈ S.full → g ∈ S.full → u ∈ S.full) : F.Reached G R u := by
  intro S hs hr
  obtain ⟨T,ht,hv,hf⟩ := hf S hs hr
  obtain ⟨U,hu,hw,hg⟩ := hg T ht (hr.trans hv)
  exact ⟨U,hu,hv.trans hw,h U (hw hf) hg⟩

variable (F G R)
def reachable : B.GermRing where
  ring :=
    { carrier := F.Reached G R
      zero_mem' := Reached.now R.full.zero_mem
      one_mem' := Reached.now R.full.one_mem
      add_mem' := fun h k => Reached.binary h k (fun S => S.full.add_mem)
      mul_mem' := fun h k => Reached.binary h k (fun S => S.full.mul_mem)
      neg_mem' := fun h => Reached.neg h }
  germ := fun h he => Reached.congr h he
  constants c := Reached.now (fun k => Layer.constants R k c)

variable {G R}

lemma reached_many {I : Type} {u : I → B.Scalar} (k : Finset I) (hu : ∀ i,F.Reached G R (u i))
    {S} (hs : F.valid G S) (hr : R.full ≤ S.full) :
    ∃ T,F.valid G T ∧ S.full ≤ T.full ∧ ∀ i ∈ k,u i ∈ T.full := by
  classical
  induction k using Finset.induction with
  | empty => exact ⟨S,hs,le_rfl,by simp⟩
  | insert i k _ ih =>
    obtain ⟨T,ht,hv,hk⟩ := ih
    obtain ⟨V,hV,hw,hi⟩ := hu i T ht (hr.trans hv)
    refine ⟨V,hV,hv.trans hw,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hi
    exact hw (hk j hj)

lemma reachable_operates : (F.reachable G R).Operates := by
  intro I _ U b u h ht hu S hs hr
  obtain ⟨T,hT,hv,he⟩ := F.reached_many Finset.univ h hs hr
  obtain ⟨V,hV,hw,hg⟩ := F.tuple hT (fun i => he i (Finset.mem_univ i)) (ht.mono_left B.ranges_le_nearby) hu
  exact ⟨V,hV,hv.trans hw,hg⟩

theorem extend (hr : F.valid G R) (hf : f ∈ R.envelope.ring) :
    ∃ S,F.valid G S ∧ R.full ≤ S.full ∧ f ∈ S.full :=
  hf (F.reachable G R) F.reachable_operates (fun _ h => Reached.now h) R hr le_rfl

end Hilbert16.Insertion.StateGraph.Recipe
