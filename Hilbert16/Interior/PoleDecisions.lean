module

public import Hilbert16.Interior.DecisionList
public import Hilbert16.Interior.PoleInitial

@[expose] public section

/-! # Compact encoding of the physical tests for the pole split -/

noncomputable section
open Set
namespace Hilbert16.Interior.Poles.Initial
open Base Scalar Projection Dulac

variable {m : ℕ} {ε : ℝ} (W : Initial m ε) (A : Code m W.small) (r : Ray m)

def test (l : Mode m W.centers) (p : Connector.Data m) (x u : ℝ) : Prop :=
  match l with
  | .center => u = 0
  | .constant => 0 < u ∧ rawNum A p r x = 0
  | .box j b =>
    let s := (j.radius A r).eval p (A.clock p x)
    0 < u ∧ Comparable W.H u s ∧ |u/s-b.val| < width W.H/2
  | .annulus i f => 0 < u ∧ Far A p r x u W.H i f

theorem test_iff {p : Connector.Data m} {I : Set ℝ} (B : Slice p I A) (l : Mode m W.centers) (x u : ℝ) :
    W.test A r l p x u ↔ W.fits B r x u l := by cases l <;> rfl

def physicalOffset (p : Connector.Data m) (z : Plane) := r.sign*(z.2-(A.run p z.1 (.center r)).re)

def candidate (k : Fin (m+1)) (l : Mode m W.centers) (p : Connector.Data m) (z : Plane) :=
  let u := W.physicalOffset A r p z
  (∀ j : Fin k.val, u ≤ ‖(u:ℂ)-A.run p z.1 (.pole r (index k j))‖) ∧ W.test A r l p z.1 u

theorem candidate_iff {p : Connector.Data m} {I : Set ℝ} (B : Slice p I A)
    (l : Mode m W.centers) (z : Plane) (hz : z.1 ∈ I) :
    W.candidate A r B.degree l p z ↔
      let u := r.offset (B.roots z.1) z.2
      B.isNearest r z.1 u ∧ W.fits B r z.1 u l := by
  unfold candidate physicalOffset
  rw [B.agrees hz]
  exact and_congr_right fun _ => test_iff _ _ _ B ..

variable {α E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {s : α → Set E} (p : α → Connector.Data m) {x u : α → E → ℝ}

theorem decide_far (hx : Known s x) (hu : Known s u) (hr : ∀ a z, z ∈ s a → x a z ∈ A.region (p a))
    (i : Fin (m+1)) (l : Fin (m+1) → Bool) :
    Decision s (fun a z => Far A (p a) r (x a z) (u a z) W.H i l) := by
  have h := hx.domain
  have H := Known.const h W.H
  have N (j) := hx.bare p A hr (.num r j)
  have P (j) := (hx.bare p A hr (.pole r j)).norm
  have v := fun j => (N j).norm.mul (hu.pow j.val)
  have ht (j) : Decision s (fun a z => j ≠ i →
      W.H*(‖rawNum A (p a) r (x a z) j‖ * u a z^j.val) ≤ ‖rawNum A (p a) r (x a z) i‖ * u a z^i.val) := by
    by_cases he : j = i
    · simpa [he] using Decision.parameter h (fun _ => True)
    exact ((H.mul (v j)).le (v i)).congr fun _ _ _ => ⟨fun h _ => h,fun h => h he⟩
  have he (j) : Decision s (fun a z =>
      if l j then W.H*u a z ≤ ‖rawPole A (p a) r (x a z) j‖ else W.H*‖rawPole A (p a) r (x a z) j‖ ≤ u a z) := by
    split
    · exact (H.mul hu).le (P j)
    exact (H.mul (P j)).le hu
  refine (((N i).ceq.not.and (Decision.all h ht)).and (Decision.all h he)).congr fun _ _ _ => ?_
  exact ⟨fun h => ⟨⟨h.1.1,h.1.2⟩,h.2⟩,fun h => ⟨⟨h.1.alive,h.1.small⟩,h.2⟩⟩

theorem decide_test (hx : Known s x) (hu : Known s u) (hr : ∀ a z, z ∈ s a → x a z ∈ A.region (p a))
    (l : Mode m W.centers) : Decision s (fun a z => W.test A r l (p a) (x a z) (u a z)) := by
  have h := hu.domain
  cases l with
  | center => exact hu.eq (Known.const h 0)
  | constant =>
    have he := Decision.all h fun j => (hx.bare p A hr (.num r j)).ceq
    exact hu.test.and (he.congr fun _ _ _ => ⟨fun h => funext h,fun h j => congrFun h j⟩)
  | box j b =>
    have H := Known.const h W.H
    have hs := (hx.clock p A).radius p (fun a z h => (hr _ _ h).1.le) (j.radius A r)
    have hc := (hu.le (H.mul hs)).and (hs.le (H.mul hu))
    have hb := ((hu.div hs).sub (Known.const h b.val)).abs.lt (Known.const h (width W.H/2))
    exact hu.test.and (hc.and hb)
  | annulus i f => exact hu.test.and (W.decide_far A r p hx hu hr i f)

theorem decide_candidate {s : α → Set Plane} (hs : Encoded s)
    (hr : ∀ a z, z ∈ s a → z.1 ∈ A.region (p a)) (k : Fin (m+1)) (l : Mode m W.centers) :
    Decision s (fun a z => W.candidate A r k l (p a) z) := by
  have h := Known.ident hs
  have hu : Known s (fun a z => W.physicalOffset A r (p a) z) :=
    (Known.const hs r.sign).mul (h.snd.sub (h.fst.run p A hr (.center r)).re)
  have hn := Decision.all hs (fun j : Fin k.val => hu.le (hu.ofReal.sub (h.fst.run p A hr (.pole r (index k j)))).norm)
  exact hn.and (W.decide_test A r p h.fst hu hr l)

end Hilbert16.Interior.Poles.Initial
