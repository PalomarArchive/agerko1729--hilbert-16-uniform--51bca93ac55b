module

public import Hilbert16.Flags.DeckVisits
public import Hilbert16.Flags.Intrinsic.DeckRows
public import Hilbert16.Flags.Intrinsic.RegisterLimits

@[expose] public section

/-! Registers assembled from independent raw samplings
and a separate collection of fixed-anchor tests. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Deck
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) (bg : Fin (n+1) → (ι → ℂ) → ℂ) (y : ι → ℝ)

structure SampleSet where
  β : Type
  m : Filter β
  D : L.Deck m ι
  A : ℝ
  B : ℝ
  p : ℝ
  M : ℝ
  d : ℕ
  k : ℕ
  H : D.Data bg y M A B p d k
  base : β × ℂ → Point n (ι→ℂ)

variable {L bg y}
lemma Inward.late {β : Type} {m : Filter β} {D : L.Deck m ι} {A B p : ℝ} {i : Fin (n+1)} {s : Filter (β × ℂ)}
    (h : D.Inward bg y B A p i s) : s ≤ late m B :=
  ((h.1 1 one_pos).trans inf_le_left).trans inf_le_left

namespace SampleSet
variable (P : SampleSet L bg y) [l.NeBot] (S : Set (SampleSet L bg y)) (E : L.Register bg y)
  {i : Fin (n+1)} {U : Tree n (ι→ℂ) (n+1)} {J : Set (ι→ℂ)} {c : ℂ}

def joints (q : ℕ) : Set (Junction n (ι→ℂ)) := {z | ∃ i : Fin (n+1),i.val=q ∧
    ∃ s,∃ hs : Tendsto (Complex.re ∘ coord i ∘ P.D.raw bg i) s atTop,
      P.D.Inward bg y P.B P.A P.p i s ∧ z = P.D.junction bg P.base i s hs}

def register : L.Register bg y where
  active i := E.active i ∪ {s | ∃ P ∈ S,s=P.H.sight i}
  edge q := E.edge q ∪ {j | ∃ P ∈ S,j ∈ P.joints q}

variable {S}
lemma accepted (h : P ∈ S) : P.H.Accepted P.base (register S E) :=
  ⟨fun _ => .inr ⟨P,h,rfl⟩,fun i s hs ht => .inr ⟨P,h,i,rfl,s,hs,ht,rfl⟩⟩

lemma extra : E.Fewer (register S E) := ⟨fun _ _ => Or.inl,fun _ _ => Or.inl⟩

variable {P E}

lemma fewer {T : Set (SampleSet L bg y)} {F : L.Register bg y} (ht : S ⊆ T) (he : E.Fewer F) :
    (register S E).Fewer (register T F) := by
  constructor
  · rintro i s (hs|⟨P,hp,hs⟩)
    · exact .inl (he.1 i hs)
    exact .inr ⟨P,ht hp,hs⟩
  rintro q j (hj|⟨P,hp,hj⟩)
  · exact .inl (he.2 q hj)
  exact .inr ⟨P,ht hp,hj⟩

lemma ends (h : E.EndsIn J) (hb : ∀ P ∈ S,∀ᶠ x in late P.m P.B,(P.base x).2 ∈ J) :
    (register S E).EndsIn J := by
  rintro j (hj|⟨P,hp,i,hi,s,hs,hu,rfl⟩)
  · exact h j hj
  have he : i=0 := Fin.ext hi
  change ∀ᶠ x in s,(P.D.previous bg P.base i x).2 ∈ J
  rw [previous,ite_eq_left he]
  exact (hb P hp).filter_mono hu.late

theorem limits (h : E.Limits U c) (hc : U.Cleared J 0)
    (hv : ∀ P ∈ S,P.D.Coverage bg P.B P.A P.p c U le_rfl)
    (hb : ∀ P ∈ S,∀ᶠ x in late P.m P.B,(P.base x).2 ∈ J)
    (hz : ∀ P ∈ S,Tendsto (fun x => U.centerValue (P.base x).2) (late P.m P.B) (𝓝 c)) :
    (register S E).Limits U c := by
  constructor
  · rintro i hi s (hs|⟨P,hp,rfl⟩)
    · exact h.active _ hi _ hs
    exact ((hv P hp).row hi).1
  · rintro i hi j (hj|⟨P,hp,r,hr,s,hs,hu,rfl⟩)
    · exact h.edge _ hi _ hj
    have he := Fin.ext hr
    subst r
    exact ((hv P hp).inward hc hu ((hb P hp).filter_mono hu.late) ((hz P hp).mono_left hu.late) hs).1
  rintro i hi j (hj|⟨P,hp,r,hr,s,hs,hu,rfl⟩)
  · exact h.exclude _ hi _ hj
  have he := Fin.ext hr
  subst r
  exact ((hv P hp).inward hc hu ((hb P hp).filter_mono hu.late) ((hz P hp).mono_left hu.late) hs).2

end SampleSet
end Hilbert16.Flags.Layout.Deck
