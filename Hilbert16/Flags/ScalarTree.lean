module

public import Hilbert16.Flags.ScalarBand
public import Hilbert16.Flags.RowWords

@[expose] public section

/-! Attach the formal coefficients to admissible child trees.
The coefficient of exponent zero can be prescribed, which keeps
the remaining regular child equation and its ordinary centre. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Spectrum
open Exponent TrialSegment
variable {R T : Type*} [CommRing R] [CommRing T] (S : Spectrum 1)

open Transfer
variable {n q : ℕ} {Y : Type} (F : Point n Y → ℂ)
  (C : ScalarArray (Point n Y → ℂ)) (H : Point n Y → ℂ) (E : ScalarArray (Point n Y → ℂ))
variable (d₀ : Tree n Y q) (P : Tree n Y q → Prop)

structure OutputTree where
  tree : Tree n Y (q+1)
  field : tree.root = F
  support : tree.support = S.realSupport
  centre : tree.next 0 = d₀
  off : ∀ t ∉ S.realSupport.set, tree.next t = 0
  child : ∀ t, P (tree.next t)
  coeff : ∀ t, (tree.next t).root = (S.output C H E).coeff (rate t)

theorem attach (A : Subring (Point n Y → ℂ)) (hc : ∀ p ∈ S.M, ∀ k, C p k ∈ A)
    (hi : H ∈ A) (he : ∀ p ∈ S.M, ∀ k, E p k ∈ A) (h₀ : P d₀) (h₁ : d₀.root = E 0 0) (hz : P 0)
    (hA : ∀ r ∈ A, ∃ T : Tree n Y q,P T ∧ T.root = r) : Nonempty (S.OutputTree F C H E d₀ P) := by
  have hz' : (0:ℝ) ∈ S.realSupport.set := S.mem_realSupport.mpr (by simp)
  have hh (t : ℝ) : ∃ D : Tree n Y q, (t = 0 → D = d₀) ∧ (t ∉ S.realSupport.set → D = 0) ∧
      P D ∧ D.root = (S.output C H E).coeff (rate t) := by
    by_cases h : t = 0
    · subst t
      rw [rate_zero,output_zero]
      exact ⟨d₀,fun _ => rfl,fun hv => (hv hz').elim,h₀,h₁⟩
    by_cases ht : t ∈ S.realSupport.set
    · obtain ⟨D,hD,hv⟩ := hA _ (output_mem hc hi he _ (S.mem_realSupport.mp ht))
      exact ⟨D,fun he => (h he).elim,fun he => (he ht).elim,hD,hv⟩
    have hu : (S.output C H E).coeff (rate t) = 0 := by
      by_contra hv
      exact ht (S.mem_realSupport.mpr (S.output_on _ _ _ hv))
    exact ⟨0,fun he => (h he).elim,fun _ => rfl,hz,Tree.zero_root.trans hu.symm⟩
  choose T hu hv hs hd using hh
  exact ⟨.step F S.realSupport T,rfl,rfl,hu 0 rfl,hv,hs,hd⟩

namespace OutputTree
variable {S F C H E d₀ P} (D : S.OutputTree F C H E d₀ P)

theorem clean (h : d₀.Clean) : D.tree.Clean := by
  change _ ∧ (D.tree.next 0).Clean
  rw [D.centre,D.support]; exact ⟨fun _ ht => S.realSupport_nonneg ht,h⟩

theorem legal [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J : Set Y}
    (h : ∀ r, P r → r.Legal J) : D.tree.Legal J := by
  have hh : (∀ t ∉ D.tree.support.set, D.tree.next t = 0) ∧ ∀ t,(D.tree.next t).Legal J :=
    ⟨D.support.symm ▸ D.off,fun t => h _ (D.child t)⟩
  generalize D.tree = x at hh ⊢
  cases x; exact hh
end OutputTree

end Hilbert16.Flags.Spectrum
