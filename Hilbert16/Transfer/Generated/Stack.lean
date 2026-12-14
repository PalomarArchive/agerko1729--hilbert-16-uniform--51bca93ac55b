module

public import Hilbert16.Transfer.Charges
public import Hilbert16.Flags.HeadExpansion

@[expose] public section

/-! List the surviving scales in decreasing order, to index
a lexicographic exponent in §4. -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Filter Topology Generated
variable {q n : ℕ} {i j : Fin (n+1)} {c : Fin (n+1) → ℝ}

def down (h : q ≤ n+1) (u : Fin q) := u.rev.castLE h
def top (h : q+1 ≤ n+1) : Fin (n+1) := ⟨q,h⟩

lemma down_val (h : q ≤ n+1) (u : Fin q) : (down h u).val = q - (u.val+1) := rfl

lemma down_lt (h : q ≤ n+1) {u v : Fin q} (hu : u < v) : down h v < down h u := by
  simp only [Fin.lt_def,down_val]
  omega

lemma down_le (h : q+1 ≤ n+1) (u : Fin (q+1)) : down h u ≤ top h := by
  simp only [Fin.le_def,down_val,top]
  omega

lemma down_zero (h : q+1 ≤ n+1) : down h 0 = top h := by
  apply Fin.ext
  simp [down_val,top]

lemma down_succ (h : q+1 ≤ n+1) (u : Fin q) :
    down h u.succ = down ((Nat.le_succ _).trans h) u := by
  apply Fin.ext
  simp only [down_val,Fin.val_succ]
  omega

lemma down_exists (h : q+1 ≤ n+1) (hj : j ≤ top h) : ∃ u : Fin (q+1), down h u = j := by
  change j.val ≤ q at hj
  refine ⟨⟨q-j.val,by omega⟩,Fin.ext ?_⟩
  simp only [down_val]
  omega

def exponent (i : Fin (n+1)) (c : Fin (n+1) → ℝ) : Exponent (i.val+1) :=
  toLex fun j => c (down i.isLt j)

lemma exponent_pos (hj : j ≤ i) (h : Head c j) : 0 < exponent i c := by
  obtain ⟨u,hu⟩ := down_exists i.isLt hj
  refine ⟨u,fun v hv => ?_,?_⟩
  · exact (h.2 _ (hu ▸ down_lt i.isLt hv)).symm
  change 0 < c (down i.isLt u)
  rw [hu]; exact h.1

end Hilbert16.Flags.Layout

namespace Hilbert16.Flags.Layout.Moving

open Set Filter Topology Gluing

variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}


open Generated
variable {q : ℕ}

def stack (h : q ≤ n+1) : Fin q → β × ℂ → ℂ := fun u => T.Z (down h u)

lemma stack_head (h : q+1 ≤ n+1) : T.stack h 0 = T.Z (top h) := by rw [stack,down_zero]

lemma stack_tail (h : q+1 ≤ n+1) : Fin.tail (T.stack h) = T.stack ((Nat.le_succ _).trans h) := by
  funext u; exact congrArg T.Z (down_succ h u)

lemma charge_eq (c : Fin (n+1) → ℝ) (i : Fin (n+1)) (x) :
    charge (T.stack i.isLt) (exponent i c) x = T.layer c (Finset.Iic i) x := by
  refine Finset.sum_bij (fun u _ => down i.isLt u) (fun u _ => Finset.mem_Iic.mpr (down_le _ u)) ?_ ?_ ?_
  · intro u _ v _ he
    have ht := congrArg Fin.val he
    simp only [down_val] at ht
    exact Fin.ext (by omega)
  · intro j hj
    obtain ⟨u,hu⟩ := down_exists i.isLt (Finset.mem_Iic.mp hj)
    exact ⟨u,Finset.mem_univ _,hu⟩
  intro u _
  exact Complex.real_smul

lemma nested_core (hj : j < i) (k) : T.points k (T.sector i) ≤ T.points k (T.core j 1) :=
  T.points_le le_rfl ((T.here _ _).mono fun x hx => (T.D x.1).core_nested hj hx.1)

lemma re_little (hj : j < i) (he : ε ∈ Ioc (0:ℝ) 1) (k) :
    Asymptotics.IsLittleO (T.points k (T.core i ε)) (T.re j) (T.re i) := by
  have ht := T.core_sector i k he
  refine Asymptotics.isLittleO_iff.mpr fun d hd => ?_
  filter_upwards [T.core_order hj he hd k,(T.nonneg k i).filter_mono ht,
    (T.nonneg k j).filter_mono (ht.trans (T.nested_log hj.le k))] with x h hp hj
  simpa [re,Real.norm_of_nonneg hp,Real.norm_of_nonneg hj] using h

lemma stack_separated [m.NeBot] (h : q+1 ≤ n+1) (he : ε ∈ Ioc (0:ℝ) 1) (k) :
    Generated.Separated (T.stack h) (T.points k (T.core (top h) ε)) := by
  constructor
  · intro u
    exact (T.re_large _ k).mono_left ((T.core_zone _ _ he).trans (T.zone_le (down_le h u) k))
  intro u v hv
  change Asymptotics.IsLittleO _ (T.re (down h v)) (T.re (down h u))
  rcases (down_le h u).eq_or_lt with hh | hh
  · rw [← hh]; exact T.re_little (down_lt h hv) he k
  exact (T.re_little (down_lt h hv) ⟨one_pos,le_rfl⟩ k).mono
    ((T.core_sector _ _ he).trans (T.nested_core hh k))

lemma first_character (h : q+1 ≤ n+1) (a : ℝ) :
    character (T.stack h) (.ofAdd (Exponent.cons a 0)) = Expansion.weight (T.Z (top h)) (-a) := by
  funext x
  change Complex.exp (-∑ j, ofLex (Exponent.cons a 0) j • T.stack h j x) = _
  rw [Fin.sum_univ_succ]
  simp [Exponent.cons,Expansion.weight,Complex.real_smul,T.stack_head]

end Hilbert16.Flags.Layout.Moving
