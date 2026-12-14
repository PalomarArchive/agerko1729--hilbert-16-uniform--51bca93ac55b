module

public import Hilbert16.Interior.BaseVector

@[expose] public section

/-!
# Algebraic preparation at arbitrary limiting base parameters

Translate to the nearest critical point or to zero. The
translated coefficients lie in a strictly lower-degree field
extension. Relative scales and a finite choice of simple
root patches then yield a noncancelling analytic unit.
-/

noncomputable section
open Set Filter
namespace Hilbert16.Interior.Base

variable {α X : Type} (F : Setting α X)
open Scalar

private structure Nearby (m : ℕ) (δ : ℝ) where
  i : Fin (m+1)
  j : Fin (m+1)
  patch : RootPatch (fun z : Coeff m × ℂ => poly z.1 z.2) δ

private def Nearby.fits {m δ} (k : Nearby m δ) (a : Coeff m) (c z : ℂ) : Prop :=
  let s := rootScale (shift a c) k.i k.j
  ‖z-c‖ ≤ ‖z‖ ∧ 0 < s ∧ s ≤ (m+1:ℕ)*‖z-c‖ ∧
    (framed a c s,change z c s) ∈ k.patch.inside ∧ z = c+s*k.patch.root (framed a c s)

private theorem clustered {m : ℕ} {a : X → Coeff m} {z : X → ℂ}
    (hn : ∀ᶠ x in F.filter, a x ≠ 0) (hz : ∀ᶠ x in F.filter, poly (a x) (z x) = 0) :
    ∃ c : X → ℂ, (∀ᶠ x in F.filter, c x ∈ centers (a x)) ∧
      ((∀ᶠ x in F.filter, z x = c x) ∨ ∃ δ, ∃ k : Nearby m δ, ∀ᶠ x in F.filter, k.fits (a x) (c x) (z x)) := by
  classical
  obtain ⟨δ,_,S,hS⟩ := root_clusters m
  let I := Fin (m+1) × Fin (m+1) × ↥S
  let key : I → Nearby m δ := fun i => ⟨i.1,i.2.1,i.2.2⟩
  have H (x) : ∃ c, a x ≠ 0 → poly (a x) (z x) = 0 → c ∈ centers (a x) ∧
      (z x = c ∨ ∃ i, (key i).fits (a x) c (z x)) := by
    by_cases h : a x ≠ 0 ∧ poly (a x) (z x) = 0
    · obtain ⟨c,hc,he,hh⟩ := hS _ _ h.1 h.2
      refine ⟨c,fun _ _ => ⟨hc,?_⟩⟩
      rcases hh with h|⟨i,j,_,_,_,hs,_,hl,R,hR,hg,hz⟩
      · exact Or.inl h
      exact Or.inr ⟨(i,j,⟨R,hR⟩),he,hs,hl,hg,hz⟩
    exact ⟨0,fun hn he => (h ⟨hn,he⟩).elim⟩
  choose c hc using H
  have h := (hn.and hz).mono fun x h => hc x h.1 h.2
  refine ⟨c,h.mono fun _ h => h.1,?_⟩
  rcases Ultrafilter.eventually_or.mp (h.mono fun _ h => h.2) with he|he
  · exact Or.inl he
  obtain ⟨i,hi⟩ := Ultrafilter.eventually_exists_iff.mp he
  exact Or.inr ⟨δ,key i,hi⟩

theorem algebraic_form (n : ℕ) {z : X → ℂ} (hz : Algebraic (K F) n (germ F z)) : Form F z := by
  induction n generalizing z with
  | zero =>
    obtain ⟨q,hq,hd,he⟩ := hz
    have hn := derivative_nonzero hq he
    rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd),Polynomial.derivative_C] at hn
    exact (hn rfl).elim
  | succ n ih =>
    obtain ⟨q,hq,hd,he⟩ := hz
    obtain ⟨a,ha⟩ := reading F q hd
    obtain ⟨c,hc,hk⟩ := clustered F (ha.nonzero hq hd) (ha.root he)
    have H (u : X → ℂ) (hu : germ F u ∈ IntermediateField.adjoin (K F) {germ F c}) : Form F u := by
      rcases ha.center hd (derivative_nonzero hq he) hc with he|he
      · rw [he,IntermediateField.adjoin_zero,IntermediateField.mem_bot] at hu
        obtain ⟨v,hv⟩ := hu
        exact rational_form F (hv ▸ v.property)
      exact ih (he.extension hu)
    have h₁ := H c (IntermediateField.mem_adjoin_simple_self _ _)
    have h₂ := fun i => H _ (ha.shift c i)
    rcases hk with h|⟨δ,k,h⟩
    · exact h₁.congr (h.mono fun _ h => h.symm)
    exact patch_form h₁ h₂ (scale_form h₂ k.i k.j) k.patch h

abbrev Relation (α : Type) := Polynomial (CoeffRing α)

def Relation.holds (q : Relation α) (p : α) (x : ℝ) (z : ℂ) :=
  let f := q.map (sample p x)
  f ≠ 0 ∧ f.eval z = 0

theorem relation_form (q : Relation α) (z : X → ℂ)
    (h : ∀ᶠ x in F.filter, q.holds (F.parameter x) (F.variableAt x) (z x)) : Form F z := by
  let hK := (lift F).codRestrict (K F) (lift_mem F)
  let Q := q.map hK
  let p := q.map (read F)
  have he (x) : p.map (point x) = q.map (sample (F.parameter x) (F.variableAt x)) := by
    unfold p
    rw [Polynomial.map_map]
    rfl
  have hp : p.map (germ F) = Q.map (into F) := by
    unfold p Q
    rw [Polynomial.map_map,Polynomial.map_map]
    rfl
  have hn : Q ≠ 0 := by
    intro h₀
    have hh (i : Fin (q.natDegree+1)) : ∀ᶠ x in F.filter, (p.map (point x)).coeff i.val = 0 := by
      have hc := congrArg (fun a => Polynomial.coeff a i.val) hp
      simp only [h₀,Polynomial.map_zero,Polynomial.coeff_zero,Polynomial.coeff_map] at hc
      exact ((germ_eq F).mp hc).mono fun _ h => by rw [Polynomial.coeff_map]; exact h
    obtain ⟨x,hx,hc⟩ := (h.and (eventually_all.mpr hh)).exists
    refine hx.1 ?_
    rw [← he,Polynomial.ext_iff]
    intro i
    rw [Polynomial.coeff_zero]
    by_cases hi : i < q.natDegree+1
    · exact hc ⟨i,hi⟩
    rw [he]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (Polynomial.natDegree_map_le.trans_lt (by omega))
  refine algebraic_form F q.natDegree ⟨Q,hn,Polynomial.natDegree_map_le,(compatible F hp z).mpr ?_⟩
  exact h.mono fun x h => by rw [he]; exact h.2

end Hilbert16.Interior.Base

