module

public import Hilbert16.Interior.PoleRows
public import Hilbert16.Interior.Partition

@[expose] public section

/-!
# Initial subdivision of every regular planar polynomial field

Exceptional vertical lines and moving centers have empty
interior. The compactly presented partition gives a uniform
number of crossing and tangent boundary pieces, even for
degenerate coefficients or multiple poles.
-/

noncomputable section
open Set Filter Metric
open scoped Topology
namespace Hilbert16.Interior.Poles.Initial
open Base Scalar Projection _root_.Hilbert16.Geometry Dulac

variable {m : ℕ} {ε : ℝ} (W : Initial m ε) {p : Connector.Data m} {z : Plane}

private theorem infinite_local {x : ℝ} {s : Set ℝ} (h : s ∈ 𝓝 x) : s.Infinite := by
  obtain ⟨l,u,⟨hl,hu⟩,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  exact (Ioo_infinite (hl.trans hu)).mono hi

theorem no_missing (hp : ¬ Vertical p.1) : interior (W.cell none p) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  have ht : ContinuousAt (fun x : ℝ => (x,z.2)) z.1 := continuousAt_id.prodMk continuousAt_const
  have he := ht.tendsto.eventually (show ∀ᶠ y in 𝓝 (z.1,z.2), y ∈ W.cell none p from mem_interior_iff_mem_nhds.mp hz)
  exact infinite_local (he.mono fun _ h => W.missing hp h) (W.book.cuts p).finite_toSet

theorem no_center {j : Row W} (hj : j.mode = .center) : interior (W.cell (some j) p) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨B,_,h⟩ := W.row_slice j ⟨z,interior_subset hz⟩
  have ht : ContinuousAt (fun y : ℝ => (z.1,y)) z.2 := continuousAt_const.prodMk continuousAt_id
  have he := ht.tendsto.eventually (show ∀ᶠ y in 𝓝 (z.1,z.2), y ∈ W.cell (some j) p from mem_interior_iff_mem_nhds.mp hz)
  have hv : {j.ray.center (B.roots z.1)} ∈ 𝓝 z.2 := by
    filter_upwards [he] with y hy
    have hv := (h _ hy).2.2
    rw [hj] at hv
    have hw := j.ray.restore (B.roots z.1) y
    change j.ray.offset (B.roots z.1) y = 0 at hv
    simpa [hv] using hw.symm
  exact infinite_local hv (finite_singleton _)

theorem state_pos {A : Code m W.small} {I} {B : Slice p I A} {u x r l} (hn : l ≠ .center)
    (hf : W.fits B r x u l) : 0 < u := by
  cases l with
  | center => exact (hn rfl).elim
  | constant => exact hf.1
  | box _ _ => exact hf.1
  | annulus _ _ => exact hf.1

theorem pole_free {i : Option (Row W)} (hp : ¬ Vertical p.1) (hz : z ∈ interior (W.cell i p)) :
    Connector.val p.1 z ≠ 0 := by
  cases i with
  | none => simp [W.no_missing hp] at hz
  | some j =>
    have hn : j.mode ≠ .center := by intro h; simp [W.no_center h] at hz
    obtain ⟨B,_,h⟩ := W.row_slice j ⟨z,interior_subset hz⟩
    obtain ⟨hx,hb,hu⟩ := h z (interior_subset hz)
    have he := W.state_pos hn hu
    have hl := B.moving.factor _ hx
    have hh : poly (specialize p.1 z.1) z.2 ≠ 0 := by
      rw [hl.factor]
      refine mul_ne_zero hl.nonzero (Finset.prod_ne_zero_iff.mpr fun i _ => norm_pos_iff.mp ?_)
      rw [← j.ray.distance]
      exact he.trans_le (hb i)
    rw [specialized] at hh
    exact_mod_cast hh

def count := Fintype.card (Option (Row W))
def key (i : Fin W.count) := (Fintype.equivFin (Option (Row W))).symm i

theorem subdivision :
    ∃ n : ℕ, ∀ P Q : Poly, P.totalDegree ≤ m → Q.totalDegree ≤ m → P ≠ 0 →
      ∃ p : Connector.Data m, (∀ z, Connector.system p z = field P Q z) ∧ ¬ Vertical p.1 ∧
      ∃ D : Subdivision (ball 0 1) (Fin W.count) n n (field P Q),
        D.cell = fun i => interior (W.cell (W.key i) p) := by
  let f := fun z : Fin W.count × Connector.Data m => (W.key z.1,z.2)
  obtain ⟨n,hn⟩ := presented_subdivision (K := ball 0 1) (W.presented.reparam f) m
  refine ⟨n,fun P Q hP hQ h => ?_⟩
  obtain ⟨a,ha⟩ := Connector.represent hP
  obtain ⟨b,hb⟩ := Connector.represent hQ
  let p : Connector.Data m := (a,b)
  have hp := nonvertical h ha
  refine ⟨p,fun z => Prod.ext (ha z) (hb z),hp,hn p P Q hP hQ ?_ ?_ ?_⟩
  · intro i j hij
    exact (W.disjoint p ((Fintype.equivFin _).symm.injective.ne hij)).mono interior_subset interior_subset
  · intro z _ hv hi
    obtain ⟨i,hi⟩ := mem_iUnion.mp hi
    exact W.pole_free hp hi ((ha z).trans hv)
  intro z hz
  obtain ⟨i,hi,_⟩ := W.partition p hz
  refine Or.inr ⟨Fintype.equivFin _ i,?_⟩
  simpa [f,key] using hi

end Hilbert16.Interior.Poles.Initial

