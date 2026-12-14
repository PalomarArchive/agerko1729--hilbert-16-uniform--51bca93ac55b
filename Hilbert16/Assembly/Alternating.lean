module

public import Hilbert16.Assembly.Mismatch

@[expose] public section

/-! # Interleaving connectors and interior passages -/

namespace Hilbert16.Assembly

open Set Function Dulac

variable {k : ℕ}

def index (i : I (2*k+1)) : I k := ⟨i.val / 2,by have h := i.isLt; omega⟩

def zip {A : Type} (f g : I k → A) (i : I (2*k+1)) :=
  if i.val % 2 = 0 then f (index i) else g (index i)

theorem zip_rotate {A : Type} (f g : I k → A) (i : I (2*k+1)) :
    zip f g (finRotate (2*k+1+1) i) = zip g (fun j => f (finRotate (k+1) j)) i := by
  rcases i with ⟨i,hi⟩
  by_cases h : i < 2*k+1
  · rw [finRotate_of_lt h]
    unfold zip index
    dsimp only
    by_cases he : i % 2 = 0
    · rw [ite_eq_right (show (i+1)%2 ≠ 0 by omega),ite_eq_left he]
      exact congrArg g (Fin.ext (by dsimp; omega))
    rw [ite_eq_left (show (i+1)%2 = 0 by omega),ite_eq_right he]
    rw [finRotate_of_lt (show i/2 < k by omega)]
    exact congrArg f (Fin.ext (by dsimp; omega))
  have h' : i = 2*k+1 := by omega
  subst i
  rw [finRotate_last']
  unfold zip index
  have hi' : (2*k+1)/2 = k := by omega
  simp only [Nat.zero_mod,Nat.zero_div,ite_true,hi']
  rw [ite_eq_right (show (2*k+1)%2 ≠ 0 by omega),finRotate_last']

noncomputable section

variable {P Z : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {p : P} {V : Plane → Plane} {C : Set Plane}

theorem zip_target (F G : I k → Rule P Z) (u v : I k → Plane)
    (hu : ∀ i, u i ∈ C) (hv : ∀ i, v i ∈ C)
    (hf : ∀ i, ∃ z, Nonempty (Physical (F i) p V (u i,v i) z))
    (hg : ∀ i, ∃ z, Nonempty (Physical (G i) p V (v i,u (finRotate (k+1) i)) z)) :
    ∃ x, target (zip F G) p V C x := by
  choose f hf' using hf
  choose g hg' using hg
  refine ⟨(zip u v,zip f g),?_,?_⟩
  · intro i
    unfold zip
    dsimp only
    split
    · exact hu _
    exact hv _
  intro i
  rw [port_apply]
  dsimp only
  rw [zip_rotate]
  by_cases h : i.val%2 = 0
  · simpa [zip,h] using hf' (index i)
  simpa [zip,h] using hg' (index i)

end
end Hilbert16.Assembly
