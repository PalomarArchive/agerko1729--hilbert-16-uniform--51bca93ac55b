module

public import Hilbert16.Interior.ProjectedEdges
public import Hilbert16.Interior.Atlas

@[expose] public section

/-!
# From compactly presented planar partitions to passage subdivisions

Disjoint open cells may be taken as interiors of the partition
members. Boundary pieces given by equalities can be included
among the members with empty interior. There is no definability
requirement on the interiors themselves.
-/

noncomputable section
open Set Function Dulac
namespace Hilbert16.Geometry

variable {α : Type} {k d : ℕ} {K : Set Plane}

theorem presented_subdivision {s : Fin k × α → Set Plane} (hs : Projection.Presented s) (d : ℕ) :
    ∃ n, ∀ (a : α) (P Q : Poly), P.totalDegree ≤ d → Q.totalDegree ≤ d →
      (∀ i j, i ≠ j → Disjoint (interior (s (i,a))) (interior (s (j,a)))) →
      (∀ x ∈ K, (field P Q x).1 = 0 → x ∉ ⋃ i, interior (s (i,a))) →
      (∀ x ∈ K, field P Q x = 0 ∨ ∃ i, x ∈ s (i,a)) →
      ∃ D : Subdivision K (Fin k) n n (field P Q), D.cell = fun i => interior (s (i,a)) := by
  obtain ⟨n,hn⟩ := Edges.polynomial_fields hs d
  refine ⟨k*n,fun a P Q hp hq hd hv hc => ?_⟩
  let C := fun i => interior (s (i,a))
  let A := fun i => rim (s (i,a))
  let H (i : Fin k) : Pieces (field P Q) (A i) n n := Classical.choice (hn (i,a) P Q hp hq)
  have he : ∀ x ∈ K, x ∉ ⋃ i, C i → field P Q x = 0 ∨ x ∈ ⋃ i, A i := by
    intro x hx hy
    rcases hc x hx with h|⟨i,h⟩
    · exact Or.inl h
    exact Or.inr (mem_iUnion_of_mem i ⟨h,fun h' => hy (mem_iUnion_of_mem i h')⟩)
  exact ⟨(Pieces.collect H).subdivision C (fun _ => isOpen_interior) hd hv he,rfl⟩

end Hilbert16.Geometry

namespace Hilbert16.Interior
open Assembly

def RegularField (d : ℕ) :=
  {p : Poly × Poly // p.1.totalDegree ≤ d ∧ p.2.totalDegree ≤ d ∧ p.1 ≠ 0}

def RegularField.V {d : ℕ} (a : RegularField d) := field a.val.1 a.val.2

structure Partition (d : ℕ) (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] where
  count : ℕ
  set : Fin count × RegularField d → Set Plane
  presented : Projection.Presented set
  disjoint : ∀ a i j, i ≠ j → Disjoint (interior (set (i,a))) (interior (set (j,a)))
  vertical : ∀ a x, x ∈ Metric.ball 0 1 → (a.V x).1 = 0 → x ∉ ⋃ i, interior (set (i,a))
  cover : ∀ a x, x ∈ Metric.ball 0 1 → a.V x = 0 ∨ ∃ i, x ∈ set (i,a)
  size : ℕ
  ordinary : Poly → Poly → P
  chart : Fin size → Terminal (Ambient d P)
  fits : ∀ a i x y, Surface.Runs a.V (interior (set (i,a))) x y →
    ∃ U, interior (set (i,a)) ⊆ U ∧ Fits chart (param d P ordinary a.val.1 a.val.2) a.V U x y

variable {d : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

def Partition.atlas (p : Partition d P) : Atlas d P (Fin p.count) := by
  let h := Geometry.presented_subdivision (K := Metric.ball 0 1) p.presented d
  let n := h.choose
  have H (a : RegularField d) : ∃ D : Geometry.Subdivision (Metric.ball 0 1) (Fin p.count) n n a.V,
      D.cell = fun i => interior (p.set (i,a)) :=
    h.choose_spec a a.val.1 a.val.2 a.property.1 a.property.2.1
      (p.disjoint a) (p.vertical a) (p.cover a)
  let D := fun a => (H a).choose
  refine ⟨n,n,p.size,p.ordinary,p.chart,fun A B hA hB hn => D ⟨(A,B),hA,hB,hn⟩,?_⟩
  intro A B hA hB hn i x y hxy
  let a : RegularField d := ⟨(A,B),hA,hB,hn⟩
  have he : (D a).cell i = interior (p.set (i,a)) := congrFun (H a).choose_spec i
  rw [he] at hxy ⊢
  exact p.fits a i x y hxy

end Hilbert16.Interior
