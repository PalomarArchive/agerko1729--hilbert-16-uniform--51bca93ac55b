module

public import Hilbert16.Flags.TaylorSegment

@[expose] public section

/-!
# Ordered Taylor words in finitely many directions
-/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags

theorem Grade.word_bound {I T : Type*} [CommRing T] (G : Grade T) {a : ℝ} {x : I → T}
    (hx : ∀ i, G.holds a (x i)) (w : List I) :
    G.holds (w.length*a) (w.map x).prod := by
  induction w with
  | nil => simpa using G.one
  | cons i w ih => simpa [add_mul,add_comm] using G.mul (hx i) ih

namespace TrialSegment
open Implicit
variable {I : Type*} [Fintype I] [DecidableEq I]

def level (I : Type*) [Fintype I] [DecidableEq I] : ℕ → Finset (List I)
  | 0 => {[]}
  | n+1 => ((level I n) ×ˢ Finset.univ).image (fun p => p.2 :: p.1)

@[simp] theorem mem_level {n : ℕ} {w : List I} : w ∈ level I n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [level]
  | succ n ih =>
    constructor
    · intro hw
      obtain ⟨⟨v,i⟩,hp,rfl⟩ := Finset.mem_image.mp hw
      simp [ih.mp (Finset.mem_product.mp hp).1]
    · cases w with
      | nil => simp
      | cons i w =>
        intro h
        exact Finset.mem_image.mpr ⟨(w,i),Finset.mem_product.mpr
          ⟨ih.mpr (by simpa using h),Finset.mem_univ _⟩,rfl⟩

theorem sum_level_succ {A : Type*} [AddCommMonoid A] (f : List I → A) (n : ℕ) :
    ∑ w ∈ level I (n+1), f w = ∑ w ∈ level I n, ∑ i, f (i :: w) := by
  rw [level,Finset.sum_image,Finset.sum_product]
  · rintro ⟨v,i⟩ _ ⟨w,j⟩ _ he
    obtain ⟨rfl,rfl⟩ := List.cons.inj he
    rfl

def short (I : Type*) [Fintype I] [DecidableEq I] (N : ℕ) : Finset (List I) :=
  (Finset.range N).biUnion (level I)

@[simp] theorem mem_short {N : ℕ} {w : List I} : w ∈ short I N ↔ w.length < N := by
  simp [short,Finset.mem_biUnion]

theorem sum_short {A : Type*} [AddCommMonoid A] (f : List I → A) (N : ℕ) :
    ∑ w ∈ short I N, f w = ∑ j ∈ Finset.range N, ∑ w ∈ level I j, f w := by
  refine Finset.sum_biUnion ?_
  intro j _ k _ h
  exact Finset.disjoint_left.mpr fun w hj hk => h ((mem_level.mp hj).symm.trans (mem_level.mp hk))

variable {ι : Type*} {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {x : ι → X} {l : Filter ι} {U : ι → ℝ} {k : ℕ} {a : ℝ} {f : X → E}

def constantAlong (f : X → E) : ℝ × X → E := f ∘ Prod.snd

theorem constantAlong_bound (hU : Tendsto U l atTop) (hf : JetRate l U x 0 k a f) :
    Bounds l U x k a (constantAlong f) := by
  have hv {Y : Type} [NormedAddCommGroup Y] {b : ℝ} {f : X → Y}
      (h : Rate l U b (f ∘ x)) : Rate (zone l) (U ∘ Prod.fst) b (constantAlong f ∘ sample x) :=
    fun d hd => tendsto_fst.eventually (h d hd)
  induction k generalizing E a with
  | zero => exact hv hf
  | succ k ih =>
    have h := JetRate.linear (ih hf.2.2) (hU.comp tendsto_fst) liftSecond
    refine JetRate.construct (hv hf.1) ?_ h
    filter_upwards [tendsto_fst.eventually hf.2.1] with p hp
    filter_upwards [continuous_snd.tendsto (sample x p) |>.eventually hp] with z hz
    exact hz.hasFDerivAt.comp z (ContinuousLinearMap.snd ℝ ℝ X).hasFDerivAt

theorem Smooth.product {b c : ℝ × X → ℂ} (hb : Smooth l x k b) (hc : Smooth l x k c) :
    Smooth l x k (b*c) := by
  filter_upwards [hb,hc] with _ h₁ h₂
  exact h₁.mul h₂

theorem Smooth.sum {α : Type*} {s : Finset α} {g : α → ℝ × X → E}
    (hg : ∀ i ∈ s, Smooth l x k (g i)) : Smooth l x k (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact Eventually.of_forall fun _ => contDiffAt_const
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [hg i (Finset.mem_insert_self _ _),
      ih (fun _ h => hg _ (Finset.mem_insert_of_mem h))] with p h₁ h₂
    exact h₁.add h₂

omit [Fintype I] [DecidableEq I] in
theorem Smooth.word {D : I → ℝ × X → ℂ} (hd : ∀ i, Smooth l x k (D i)) (w : List I) :
    Smooth l x k (w.map D).prod := by
  induction w with
  | nil => exact Eventually.of_forall fun _ => contDiffAt_const
  | cons i w ih => exact (hd i).product ih

end TrialSegment
end Hilbert16.Flags
