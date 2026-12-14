module

public import Hilbert16.Flags.Intrinsic.RaySet
public import Hilbert16.Flags.Intrinsic.GateRegister

@[expose] public section

/-! The outward pool keeps moving, individual and common-anchor
samples before imposing an individual transition filter. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
attribute [local irreducible] sampleBorder

namespace Register
variable (P Q : L.Register bg y)

def join : L.Register bg y := ⟨fun i => P.active i ∪ Q.active i,fun i => P.edge i ∪ Q.edge i⟩
lemma join_left : P.Fewer (P.join Q) := ⟨fun _ => subset_union_left,fun _ => subset_union_left⟩
lemma join_right : Q.Fewer (P.join Q) := ⟨fun _ => subset_union_right,fun _ => subset_union_right⟩

variable {P Q} {R R' : L.Register bg y}
lemma Fewer.both (h : P.Fewer R) (g : Q.Fewer R) : (P.join Q).Fewer R :=
  ⟨fun i => union_subset (h.1 i) (g.1 i),fun i => union_subset (h.2 i) (g.2 i)⟩
lemma Fewer.join (h : P.Fewer R) (g : Q.Fewer R') : (P.join Q).Fewer (R.join R') :=
  (h.trans (R.join_left R')).both (g.trans (R.join_right R'))
end Register

namespace Outward
variable (S : Set (Deck.SampleSet L bg y)) (E : Set (TestPath.FixedSet L bg y)) (H : Set (L.RaySet bg y))

def allSamples (i : Fin (n+1)) := samples S E i ∪ RaySet.cases H i
def together : L.Outward bg y := collect (allSamples S E H)

variable [l.NeBot]
def innerTriple := (Deck.SampleSet.register S (TestPath.FixedSet.register E)).join (RaySet.inner H)
def triple := (together S E H).testing (innerTriple S E H)

omit [l.NeBot] in
lemma together_left (i) : (mixed S E).pool i ≤ (together S E H).pool i :=
  collect_mono L bg y _ (fun _ => subset_union_left) i
omit [l.NeBot] in
lemma together_right (i) : (RaySet.outer H).pool i ≤ (together S E H).pool i :=
  collect_mono L bg y _ (fun _ => subset_union_right) i

lemma triple_left : (single S E).Fewer (triple S E H) :=
  testing_mono (together_left S E H) (Register.join_left ..)
lemma triple_right : (RaySet.register H).Fewer (triple S E H) :=
  testing_mono (together_right S E H) (Register.join_right ..)

variable {S E H} {S' : Set (Deck.SampleSet L bg y)} {E' : Set (TestPath.FixedSet L bg y)} {H' : Set (L.RaySet bg y)}
theorem triple_mono (hs : S' ⊆ S) (he : E' ⊆ E) (hr : H' ⊆ H) :
    (triple S' E' H').Fewer (triple S E H) := by
  have h : ∀ i,allSamples S' E' H' i ⊆ allSamples S E H i := by
    rintro i _ ((⟨P,hp,h⟩|⟨P,hp,h⟩)|⟨P,hp,h⟩)
    · exact .inl (.inl ⟨P,hs hp,h⟩)
    · exact .inl (.inr ⟨P,he hp,h⟩)
    exact .inr ⟨P,hr hp,h⟩
  have hx : (RaySet.inner H').Fewer (RaySet.inner H) :=
    ⟨fun _ _ ⟨P,hp,hx⟩ => ⟨P,hr hp,hx⟩,fun _ _ ⟨P,hp,hx⟩ => ⟨P,hr hp,hx⟩⟩
  exact testing_mono (S:=together S E H) (R:=together S' E' H') (collect_mono L bg y _ h)
    ((Deck.SampleSet.fewer hs (TestPath.FixedSet.fewer he)).join hx)

end Outward

variable {β : Type} {m : Filter β} {A B U p : ℝ} {r : Option ℝ} {T : L.Moving m A B U p r}
  {W : Fin (n+1) → β × ℂ → ℂ} {X : ℕ → β × ℂ → Point n (ι→ℂ)} {R S : L.Outward bg y}
lemma Moving.OutwardTest.extend (h : T.OutwardTest R W X) (he : ∀ i,R.pool i ≤ S.pool i) :
    T.OutwardTest S W X :=
  ⟨h.trials,h.phase,fun i => let ⟨t,ht⟩ := h.samples i; ⟨t,ht.mono_right (he i)⟩⟩

end Hilbert16.Flags.Layout
