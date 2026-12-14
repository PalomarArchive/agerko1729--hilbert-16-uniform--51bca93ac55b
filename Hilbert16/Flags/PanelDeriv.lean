module

public import Hilbert16.Flags.PanelTangent

@[expose] public section

/-! Admissibility of the derivative, once the differentiated
tests and the derivatives of the child fields are known. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags
open Transfer Expansion Spectrum Exponent
variable {n q : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {D E : Tree n Y q} {J : Set Y}
local notation "X" => Point n Y
local notation "Ω" => X → ℂ

namespace Panels
variable {P : Panels n Y} {D E : Tree n Y (q+1)} {f : Point n Y → ℂ} {H : ℝ → Point n Y → ℂ}
  {d : Tree n Y q}

theorem Fits.euler (h : P.Fits J D) (k : P.Fits J E) (t : ℝ) :
    D.eulerCoeff E t ∈ P.ring J q := by
  apply (P.ring J q).sum_mem
  intro a _
  refine (P.ring J q).mul_mem ?_ (k.next _).mem
  exact (P.ring J q).mul_mem ⟨_,Fits.constant _,constant_root (-(a.1:ℂ))⟩ (h.next _).mem

theorem Fits.derivative (h : P.Fits J D) (k : P.Fits J E) (he : 0 ∈ lowerBounds E.support.set)
    (hf : f ∈ P.fields (q+1)) (hH : ∀ t,H t ∈ P.ring J q)
    (ho : ∀ t ∉ D.support.set,H t = 0) (hd : P.Fits J d) (hv : d.root = H 0)
    (ht : ∀ p ∈ P.casesAt q,Support.Transitions p.l (Complex.re ∘ p.phase) (f ∘ p.before)
      D.support (D.tangentAt E H p.before p.after p.phase)) :
    ∃ N : Tree n Y (q+1),P.Fits J N ∧ N.root = f ∧
      (0 ∈ lowerBounds D.support.set → 0 ∈ lowerBounds N.support.set ∧ N.next 0 = d) := by
  let S := D.tangentSupport E
  let G := D.tangentCoeff E H
  have hg (t) : G t ∈ P.ring J q := (P.ring J q).add_mem (hH t) (h.euler k t)
  have hh (t) : ∃ v,P.Fits J v ∧ v.root = G t ∧ (t ∉ S.set → v = 0) ∧
      (t = 0 → 0 ∈ lowerBounds D.support.set → v = d) := by
    by_cases hn : t ∈ S.set
    · by_cases ha : t = 0 ∧ 0 ∈ lowerBounds D.support.set
      · rcases ha with ⟨rfl,ha⟩
        refine ⟨d,hd,?_,fun ht => (ht hn).elim,fun _ _ => rfl⟩
        rw [show G 0 = H 0 + D.eulerCoeff E 0 from rfl,D.eulerCentre E ha he,add_zero]
        exact hv
      obtain ⟨v,hv,hv'⟩ := hg t
      exact ⟨v,hv,hv',fun ht => (ht hn).elim,fun ht hd => (ha ⟨ht,hd⟩).elim⟩
    refine ⟨0,Fits.zero,?_,fun _ => rfl,fun ht _ => (hn (.inl ht)).elim⟩
    rw [Tree.zero_root,show G t = H t + D.eulerCoeff E t from rfl,
      ho _ (fun hs => hn (.inr (.inl hs))),D.euler_off E _ (fun hs => hn (.inr (.inr hs))),zero_add]
  choose R hR hr h₀ h₁ using hh
  let N := Tree.step f S R
  refine ⟨N,⟨⟨h₀,fun t => (hR t).legal⟩,hf,?_,fun t => (hR t).checked⟩,rfl,
    fun hv => ⟨D.tangentSupport_nonneg E hv he,h₁ 0 rfl hv⟩⟩
  intro p hp
  have ha := Tree.Crossing.derivative (h.checked.2.1 p hp) (k.checked.2.1 p hp) he
    (p.large.eventually_ge_atTop 0) ho (ht p hp)
  have hu : Tree.crossingTerm p.after p.phase N = Tree.incomingTerm p.after p.phase G := by
    funext t
    change weight _ _ * ((R t).root ∘ p.after) = _
    rw [hr];rfl
  unfold Junction.crosses Tree.Crossing
  rw [hu];exact ha

end Panels

end Hilbert16.Flags
