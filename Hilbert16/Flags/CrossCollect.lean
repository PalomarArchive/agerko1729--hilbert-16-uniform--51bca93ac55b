module

public import Hilbert16.Flags.CrossIncrement

@[expose] public section

/-! Locally finite sums of expansions with parent and child at
different inputs. The comparison functions of the individual
terms need only sum to the parent to the requested order. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Transfer.Tree
open Expansion Flags Generated TrialSegment
variable {n q : ℕ} {X Y I : Type} {l : Filter X} {x y : X → Point n Y}
  {W f g : X → ℂ} {D E : Tree n Y (q+1)} {V : Tree n Y q} {J : Set Y}
local notation "U" => Complex.re ∘ W

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {T : I → Tree n Y (q+1)}
    {R : Point n Y → ℂ} {a : I → X → ℂ}

theorem readCut_collect (Q : Local T) (hl : ∀ t,(T t).Legal J) {d : ℝ} {s : Finset I}
    (hs : Q.index d ⊆ s) :
    readCut y W (Q.collect R) d = ∑ t ∈ s,readCut y W (T t) d := by
  have he (u : ℝ) (hu : u ∈ Q.parents.cut d) :
      crossingTerm y W (Q.collect R) u = ∑ t ∈ s,crossingTerm y W (T t) u := by
    change weight W (-u) * ((Q.children u).root ∘ y) = _
    rw [Q.children_root u s ((Q.mono_index (Support.mem_cut.mp hu).2).trans hs)
      (fun j => (hl j).unroll.1 u)]
    ext; simp only [Pi.mul_apply,comp_apply,Finset.sum_apply,Finset.mul_sum,crossingTerm]
  change (∑ u ∈ Q.parents.cut d,crossingTerm y W (Q.collect R) u) = _
  rw [Finset.sum_congr rfl he,Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  symm
  refine Finset.sum_subset (Q.cut_subset t d) fun u hu hn => ?_
  have hm : u ∉ (T t).support.set := fun ht => hn (Support.mem_cut.mpr ⟨ht,(Support.mem_cut.mp hu).2⟩)
  rw [crossingTerm,(hl t).unroll.1 u hm,zero_root]
  ext; simp

theorem Released.collect (Q : Local T) (hl : ∀ t,(T t).Legal J)
    (hh : ∀ t,Released y W l (T t) (a t))
    (hp : ∀ d,∃ s,Q.index d ⊆ s ∧ Estimate l U (f - ∑ t ∈ s,a t) d) :
    Released y W l (Q.collect R) f := by
  intro d
  obtain ⟨s,hs,h⟩ := hp d
  change Estimate _ _ (f - readCut y W _ d) _
  rw [readCut_collect Q hl hs]
  have ht : Estimate l U (∑ t ∈ s,(a t - readCut y W (T t) d)) d :=
    Estimate.sum fun t _ => hh t d
  have he := h.add ht
  rwa [Finset.sum_sub_distrib,sub_add_sub_cancel] at he

def mixedAt (a : I → X → ℂ) (v : X → ℂ) (w : List I) (u : X) := v u * (w.map (fun i => a i u)).prod

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
theorem Released.mixed (h : ∀ i,Released y W l (T i).increment (a i))
    (hv : Subexponential l U (V.root ∘ y)) (hu : ∀ᶠ z in l,0 ≤ (W z).re) (w : List I) :
    Released y W l (mixed T V w) (mixedAt a (V.root ∘ y) w) := by
  induction w with
  | nil =>
    have he : mixedAt a (V.root ∘ y) [] = V.root ∘ y := by ext; simp [mixedAt]
    rw [he]
    exact Released.lift hv
  | cons i w ih =>
    have he : mixedAt a (V.root ∘ y) (i::w) = a i * mixedAt a (V.root ∘ y) w := by
      ext; simp [mixedAt,mul_left_comm]
    rw [he]
    exact (h i).product ih hu

end Hilbert16.Transfer.Tree
