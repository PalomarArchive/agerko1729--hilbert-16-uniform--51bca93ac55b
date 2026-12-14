module

public import Hilbert16.Flags.FlatSlope
public import Hilbert16.Flags.Variations.Own

@[expose] public section

/-! Finite exponential prices are stable under the
linear algebra of an ordinary projection. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags
open Transfer Spectrum Expansion Implicit
namespace Grade
variable {T : Type} [CommRing T] {G : Grade T} {v w : T}

theorem Priced.add (h : G.Priced v) (k : G.Priced w) : G.Priced (v+w) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  exact ⟨min a b,G.add (G.weaken ha (min_le_left ..)) (G.weaken hb (min_le_right ..))⟩

theorem Priced.neg (h : G.Priced v) : G.Priced (-v) := ⟨_,G.neg h.choose_spec⟩

theorem Priced.mul (h : G.Priced v) (k : G.Priced w) : G.Priced (v*w) :=
  ⟨_,G.mul h.choose_spec k.choose_spec⟩

theorem Priced.sum {J : Type} (s : Finset J) (u : J → T) (h : ∀ j ∈ s,G.Priced (u j)) :
    G.Priced (∑ j ∈ s,u j) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0,G.zero _⟩
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem Priced.restrict {J : Type} [Fintype J] {v w d : J → T} {k : T}
    (hv : ∀ j,G.Priced (v j)) (hw : ∀ j,G.Priced (w j))
    (hd : ∀ j,G.Priced (d j)) (hk : G.Priced k) (j : J) : G.Priced (restrictSlope v w d k j) := by
  have h : G.Priced (dot v d) := Priced.sum _ _ fun j _ => (hv j).mul (hd j)
  rw [restrictSlope,sub_eq_add_neg]
  exact (hv j).add (((h.mul hk).mul (hw j)).neg)

end Grade

theorem ExpBound.priced {β : Type} {m : Filter β} {Z F : β → ℂ}
    (h : ExpBound m (Complex.re ∘ Z) F) (hz : Tendsto (Complex.re ∘ Z) m atTop) :
    (valueGrade hz).Priced F := by
  obtain ⟨a,_,ha⟩ := Response.growth_rate hz h
  exact ⟨a,ha⟩

end Hilbert16.Flags
