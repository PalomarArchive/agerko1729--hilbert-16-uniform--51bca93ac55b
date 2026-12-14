module

public import Hilbert16.Interior.Stratify
public import Hilbert16.Interior.RationalCut
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

/-!
# Uniform boundary complexity for rational cuts (§12.34)

One polynomial controls all exceptional times. If the
tangency determinant vanishes identically, use a nonzero
component of the velocity instead. Identically singular
arcs require no subdivision.
-/

namespace Hilbert16.Geometry

open Dulac Set
noncomputable section

variable {V : Plane → Plane} {σ v : ℝ → Plane} {I : Set ℝ} {n : ℕ}

theorem polynomial_cut (ho : IsOpen I) (hi : I.OrdConnected)
    (hd : ∀ t ∈ I, HasDerivAt σ (v t) t) (hc : ContinuousOn v I)
    (p q r : Polynomial ℝ) (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) (hr : r.natDegree ≤ n)
    (hz : ∀ t ∈ I, V (σ t) = 0 ↔ p.eval t = 0 ∧ q.eval t = 0)
    (he : ∀ t ∈ I, det (V (σ t)) (v t) = 0 ↔ r.eval t = 0) :
    Nonempty (Pieces V (σ '' I) (n+(n+1)) (n+1)) := by
  have card (a : Polynomial ℝ) (ha : a.natDegree ≤ n) : a.roots.toFinset.card ≤ n :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' a).trans ha)
  have avoids (a : Polynomial ℝ) (ha : a ≠ 0) (k : ℕ) {t : ℝ} (ht : t ∈ Cuts.gap a.roots.toFinset k) :
      a.eval t ≠ 0 := fun h => ht.1 (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots ha).mpr h))
  by_cases H : r = 0
  · have ht (t) (ht : t ∈ I) : det (V (σ t)) (v t) = 0 := (he _ ht).mpr (by simp [H])
    by_cases H₁ : p = 0
    · by_cases H₂ : q = 0
      · exact classify_cut ho hi hd hc (card r hr)
          (fun _ => Or.inl fun _ h => (hz _ h.1).mpr (by simp [H₁,H₂]))
      exact classify_cut ho hi hd hc (card q hq) (fun _ => Or.inr (Or.inr fun _ h =>
        ⟨fun he => avoids q H₂ _ h.2 ((hz _ h.1).mp he).2,ht _ h.1⟩))
    exact classify_cut ho hi hd hc (card p hp) (fun _ => Or.inr (Or.inr fun _ h =>
      ⟨fun he => avoids p H₁ _ h.2 ((hz _ h.1).mp he).1,ht _ h.1⟩))
  exact classify_cut ho hi hd hc (card r hr) (fun _ => Or.inr (Or.inl
    (fun _ h h' => avoids r H _ h.2 ((he _ h.1).mp h'))))

namespace RationalCut

variable {d m : ℕ} (C : RationalCut m)

theorem stratification (ho : IsOpen I) (hi : I.OrdConnected) (hw : ∀ t ∈ I, C.w.eval t ≠ 0)
    (p : Connector.Data d) :
    Nonempty (Pieces (Connector.system p) (C.curve '' I)
      (bound d m+(bound d m+1)) (bound d m+1)) := by
  refine polynomial_cut ho hi (fun t ht => C.derivative (hw t ht))
    (fun t ht => (C.continuous_tangent (hw t ht)).continuousWithinAt)
    (C.pull p.1) (C.pull p.2) (C.detector p) ((C.degree _).trans (Nat.le_add_right ..))
    ((C.degree _).trans (Nat.le_add_right ..)) (C.detector_degree p) ?_ ?_
  · intro t ht
    simp [C.eval (hw _ ht),hw _ ht,Connector.system]
  intro t ht
  simp [C.detector_eval p (hw _ ht),hw _ ht]

end RationalCut
end
end Hilbert16.Geometry
