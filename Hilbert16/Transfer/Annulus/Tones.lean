module

public import Hilbert16.Transfer.Annulus.Flatten

@[expose] public section

/-! Matching the annular charge monomials with the true
complex layers. -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour.Added
open Transfer.Sector.Annulus (Charge Grid Mesh Basic)
variable {m n : ℕ} {S : Profile m} {E : Profile n} {β : Amplitudes n}
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] {p : P} {U : Assigned S E β}
  {f : Phase (P × Amps m) (Amps n) → ℂ} {R : ℝ} {x : Input (P × Amps m) n}
  {e : Bool} {C κ : ℝ} {v : Site}

variable (F : Source U p f) (h : Admissible e C x.2.2) (i : Leg) {t : ℝ} (ht : t∈Icc (0:ℝ) 1)
open Transfer.Sector.Annulus.Site (tone factor seed phase)

lemma fast_tone (left : Bool) (k j : ℕ) (w : ℂ) :
    (locus F e x).tone (fastCharge left k j) w =
      Complex.exp (-(↑(U.G.s*k):ℂ)*(if left then (locus F e x).clock w-q x.2.2 else Q x.2.2-(locus F e x).clock w)) *
      Complex.exp (↑(U.G.s*((U.G.K:ℝ)*k-j))*diff (anchor x.2.2 left) w) := by
  let A := locus F e x
  change A.tone _ w = Complex.exp (-(↑(A.G.s*k):ℂ)*(if left then A.clock w-A.q else A.Q-A.clock w)) *
    Complex.exp (↑(A.G.s*((A.G.K:ℝ)*k-j))*diff (if left then A.q else A.Q) w)
  cases left <;> simp only [tone,factor,seed,phase,Grid.exponent,Grid.first,Grid.last,fastCharge,
    diff,Bool.false_eq_true,↓reduceIte,Transfer.Sector.power,← Complex.exp_sub,← Complex.exp_add] <;>
    congr 1 <;> push_cast <;> ring

lemma slow_tone (left : Bool) (k : ℕ) (w : ℂ) :
    (locus F e x).tone (slowCharge left k) w =
      Complex.exp (↑(Interior.rate left (U.G.s*k))*diff (anchor x.2.2 left) w) := by
  let A := locus F e x
  change A.tone _ w = Complex.exp (↑(Interior.rate left (A.G.s*k))*diff (if left then A.q else A.Q) w)
  cases left <;> simp only [tone,factor,seed,phase,Grid.exponent,Grid.first,Grid.last,slowCharge,Interior.rate,
    diff,Bool.false_eq_true,↓reduceIte,Transfer.Sector.power,← Complex.exp_sub,← Complex.exp_add] <;>
    congr 1 <;> push_cast <;> ring

include h ht

lemma distance (left : Bool) :
    (if left then (locus F e x).clock (walk C x.2.2 true i t)-q x.2.2 else
      Q x.2.2-(locus F e x).clock (walk C x.2.2 true i t)) =
        distTo (piece C x.2.2 i) left t := by
  rw [action_eq F h i ht]
  cases left
  · exact sub_eq_of_eq_add' ((h.along i).end_eq t).symm
  simp [clock]

lemma match_slow (j : Fin m) :
    slow S true x.2.2 x.1.2 (clock x.2.2 (piece C x.2.2 i) t) j =
      x.1.2 j*(locus F e x).tone (U.freq (.inl j)) (walk C x.2.2 true i t) := by
  rw [Assigned.freq,slow_tone,U.step,slow,power,(h.along i).height ht]
  rfl

lemma match_fast (j : Fin n) :
    fast E β x.2.2 (piece C x.2.2 i) x.2.1 t j =
      x.2.1 j*(locus F e x).tone (U.freq (.inr j)) (walk C x.2.2 true i t) := by
  rw [Assigned.freq,fast_tone,U.rate,U.power,distance F h i ht,fast,layer,power,(h.along i).height ht]
  rfl

theorem layers :
    Sum.elim ((annulus C S E β i).parameter (x,t)).2 ((annulus C S E β i).active (x,t)) =
      fun j => (input x).2.1 j*(locus F e x).tone (U.mesh.freq j) (walk C x.2.2 true i t) := by
  funext j
  cases j
  · exact match_slow F h i ht _
  exact match_fast F h i ht _

end Hilbert16.Interior.Contour.Added
