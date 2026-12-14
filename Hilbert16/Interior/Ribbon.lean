module

public import Hilbert16.Interior.Scene

@[expose] public section

/-!
# The filter of parameter-dependent open base intervals

This filter distinguishes an identity on whole open
fibres from agreement only at selected physical points.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene

variable {α : Type}
abbrev Line (α : Type) := α × ℝ
def project (z : Point α) : Line α := (z.1,z.2.1)
def Generic.line (U : Generic α) := U.filter.map project

structure Ribbon (U : Generic α) where
  area : α → Set ℝ
  open' : ∀ p, IsOpen (area p)
  connected : ∀ p, (area p).OrdConnected
  physical : ∀ᶠ (z : Line α) in U.line, z.2 ∈ area z.1

namespace Ribbon
variable {U : Generic α}

def set (I : Ribbon U) := {z : Line α | z.2 ∈ I.area z.1}

def inter (I J : Ribbon U) : Ribbon U :=
  ⟨fun p => I.area p ∩ J.area p,fun p => (I.open' p).inter (J.open' p),
    fun p => (I.connected p).inter (J.connected p),I.physical.and J.physical⟩

def univ (U : Generic α) : Ribbon U :=
  ⟨fun _ => Set.univ,fun _ => isOpen_univ,fun _ => ordConnected_univ,.of_forall fun _ => mem_univ _⟩

def restrict (I : Ribbon U) (q : α → Prop) (hq : ∀ᶠ (z : Line α) in U.line, q z.1) : Ribbon U := by
  classical
  refine ⟨fun p => if q p then I.area p else ∅,?_,?_,?_⟩
  · intro p; split
    · exact I.open' p
    exact isOpen_empty
  · intro p; split
    · exact I.connected p
    exact ordConnected_empty
  filter_upwards [I.physical,hq] with z hz h
  simpa [h] using hz

theorem of_restrict {I : Ribbon U} {q : α → Prop} {hq p x} (h : x ∈ (I.restrict q hq).area p) :
    x ∈ I.area p ∧ q p := by
  classical
  by_cases he : q p
  · exact ⟨by simpa [restrict,he] using h,he⟩
  simp [restrict,he] at h

theorem gap (U : Generic α) {n : ℕ} (S : α → Finset ℝ) (hS : ∀ p, (S p).card ≤ n) :
    ∃ J : Ribbon U, ∀ p x, x ∈ J.area p → x ∉ S p := by
  have hh : ∀ᶠ (z : Line α) in U.line, z.2 ∉ S z.1 := U.cuts S hS
  have he := hh.mono fun z h => Geometry.Cuts.find _ (hS z.1) h
  obtain ⟨j,hj⟩ := Ultrafilter.eventually_exists_iff.mp he
  refine ⟨⟨fun p => Geometry.Cuts.gap (S p) j.val,fun _ => Geometry.Cuts.open_gap _ _,
    fun _ => Geometry.Cuts.connected_gap _ _,hj⟩,fun _ _ h => h.1⟩

end Ribbon

namespace Generic

variable (U : Generic α)

def base : Filter (Line α) where
  sets := {s | ∃ I : Ribbon U, I.set ⊆ s}
  univ_sets := ⟨Ribbon.univ U,subset_univ _⟩
  sets_of_superset := by rintro _ _ ⟨I,hi⟩ h; exact ⟨I,hi.trans h⟩
  inter_sets := by rintro _ _ ⟨I,hi⟩ ⟨J,hj⟩; exact ⟨I.inter J,fun _ h => ⟨hi h.1,hj h.2⟩⟩

theorem line_le : ↑U.line ≤ U.base := fun _ ⟨I,h⟩ => I.physical.mono h

theorem ribbon {q : Line α → Prop} (h : ∀ᶠ z in U.base, q z) :
    ∃ I : Ribbon U, ∀ p x, x ∈ I.area p → q (p,x) := by
  obtain ⟨I,hi⟩ := h
  exact ⟨I,fun _ _ hx => hi hx⟩

theorem base_of {q : Line α → Prop} (I : Ribbon U) (h : ∀ p x, x ∈ I.area p → q (p,x)) :
    ∀ᶠ z in U.base, q z := ⟨I,fun z hz => h z.1 z.2 hz⟩

theorem near {q : Line α → Prop} (h : ∀ᶠ z in U.base, q z) :
    ∀ᶠ z in U.base, ∀ᶠ x in 𝓝 z.2, q (z.1,x) := by
  obtain ⟨I,hi⟩ := U.ribbon h
  exact U.base_of I fun p x hx => ((I.open' p).eventually_mem hx).mono (hi p)

theorem parameter {q : α → Prop} (h : ∀ᶠ (z : Line α) in U.line, q z.1) :
    ∀ᶠ z in U.base, q z.1 :=
  U.base_of ((Ribbon.univ U).restrict q h) (fun _ _ hx => (Ribbon.of_restrict hx).2)

theorem avoiding {n : ℕ} (S : α → Finset ℝ) (hS : ∀ p, (S p).card ≤ n) :
    ∀ᶠ z in U.base, z.2 ∉ S z.1 := by
  obtain ⟨J,hJ⟩ := Ribbon.gap U S hS
  exact U.base_of J hJ

end Generic
end Hilbert16.Interior.Scene

