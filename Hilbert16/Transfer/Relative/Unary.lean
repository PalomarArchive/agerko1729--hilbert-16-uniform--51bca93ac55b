module

public import Hilbert16.Transfer.Relative.Tilt

@[expose] public section

/-! Infinite Taylor collection with one small scalar
increment and an arbitrary family of lower coefficients. -/

noncomputable section

namespace Hilbert16.Transfer.Tree
open Set Filter
variable {n q : ℕ} {Y : Type}
  (D : Tree n Y (q+1)) (G : ℕ → Tree n Y q)

def unary (k : ℕ) := mixed (fun _ : Unit => D) (G k) (List.replicate k ())

lemma unary_root (k : ℕ) (x : Point n Y) :
    (D.unary G k).root x = (G k).root x * D.increment.root x^k := by
  simp [unary,mixed_root]

lemma unary_bound {a : ℝ} (ha : a ∈ lowerBounds D.increment.support.set) (k : ℕ) :
    (k:ℝ)*a ∈ lowerBounds (D.unary G k).support.set := by
  simpa only [unary,List.length_replicate] using
    mixed_bound (fun _ : Unit => D) (fun _ => ha) (G k) (List.replicate k ())

lemma unary_range {a d : ℝ} (ha : 0 < a) (hb : a ∈ lowerBounds D.increment.support.set)
    {N k : ℕ} (hN : d < N*a) (hk : ∃ t ∈ (D.unary G k).support.set, t ≤ d) : k ∈ Finset.range N := by
  obtain ⟨t,ht,he⟩ := hk
  exact Finset.mem_range.mpr (Nat.cast_lt.mp (lt_of_mul_lt_mul_right ((D.unary_bound G hb k ht).trans_lt
    (he.trans_lt hN)) ha.le))

lemma local_unary (hd : D.Clean) : Local (D.unary G) := by
  obtain ⟨a,ha,hg⟩ := exists_gap (fun _ : Unit => D) (fun _ => hd)
  refine ⟨fun d => ?_⟩
  obtain ⟨N,hN⟩ := exists_nat_gt (d/a)
  exact (Finset.range N).finite_toSet.subset fun _ hk => D.unary_range G ha (hg ()) ((div_lt_iff₀ ha).mp hN) hk

variable {D G} {V : Point n Y → ℂ} (hd : D.Clean)
include hd

lemma unary_zero : ((D.local_unary G hd).collect V).next 0 = G 0 := by
  let H := D.local_unary G hd
  have hh : H.index 0 = {0} := by
    obtain ⟨a,ha,hg⟩ := exists_gap (fun _ : Unit => D) (fun _ => hd)
    ext k
    rw [H.mem_index,Finset.mem_singleton]
    constructor
    · intro hk
      have hi := Finset.mem_range.mp (D.unary_range G ha (hg ()) (N := 1) (by simpa using ha) hk)
      omega
    rintro rfl
    exact ⟨0,rfl,le_rfl⟩
  change sum (H.index 0) (fun j => (D.unary G j).next 0) = _
  rw [hh,sum_singleton]
  simp [unary,mixed,lift,next]

lemma unary_clean (hk : (G 0).Clean) : ((D.local_unary G hd).collect V).Clean := by
  constructor
  · obtain ⟨a,ha,hg⟩ := exists_gap (fun _ : Unit => D) (fun _ => hd)
    intro t ht
    obtain ⟨k,hk⟩ := mem_iUnion.mp ht
    exact (mul_nonneg (Nat.cast_nonneg k) ha.le).trans (D.unary_bound G (hg ()) k hk)
  rwa [unary_zero hd]

end Hilbert16.Transfer.Tree
