module

public import Hilbert16.Flags.TaylorTower
public import Hilbert16.Flags.FrozenJets

@[expose] public section

/-!
# Removing discarded Taylor terms and extracting the Jacobian
-/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags
namespace TrialSegment
variable {I A T : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [CommRing T]

def lost (e : I ↪ A) (N : ℕ) := short A N \ (short I N).image (List.map e)

theorem project_words (e : I ↪ A) (N : ℕ) (G : Grade T) {b : ℝ} (D : A → T)
    (C : List A → T) (B : List I → T) (hD : ∀ i, G.holds 0 (D i))
    (hC : ∀ w ∈ lost e N, G.holds b (C w))
    (hB : ∀ w ∈ short I N, G.holds b (C (w.map e) - B w)) :
    G.holds b ((∑ w ∈ short A N, C w * (w.map D).prod) -
      ∑ w ∈ short I N, B w * (w.map (D ∘ e)).prod) := by
  have hs : (short I N).image (List.map e) ⊆ short A N := by
    rintro _ h
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp h
    simpa using hw
  rw [← Finset.sum_sdiff hs, Finset.sum_image e.injective.list_map.injOn, add_sub_assoc,
    ← Finset.sum_sub_distrib]
  refine G.add (G.sum fun w hw => G.right (hC w hw) (G.word hD w)) (G.sum fun w hw => ?_)
  rw [List.map_map,← sub_mul]
  exact G.right (hB w hw) (G.word (fun i => hD (e i)) w)

def linear (J : I → T) (w : List I) := ∑ j, if w = [j] then J j else 0

theorem linear_sum (J D : I → T) {N : ℕ} (hN : 1 < N) :
    ∑ w ∈ short I N, linear J w * (w.map D).prod = ∑ j, J j * D j := by
  simp only [linear,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_ite_eq']
  simp [hN]

theorem choose_order (W : Finset (List I)) (a b : ℝ) (hb : 0 < b) :
    ∃ N : ℕ, 1 < N ∧ a ≤ N*b ∧ W ⊆ short I N := by
  obtain ⟨k,hk⟩ := exists_nat_gt (a / b)
  let N := k + W.sup List.length + 2
  have hk' : k ≤ N := by dsimp [N]; omega
  refine ⟨N,by dsimp [N]; omega,((div_lt_iff₀ hb).mp hk).le.trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk') hb.le),?_⟩
  intro w hw
  have hh := Finset.le_sup (f := List.length) hw
  apply mem_short.mpr
  dsimp [N]
  omega

variable {ι : Type*} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {l : Filter ι} {U : ι → ℝ} {x : ι → X} {k N : ℕ} {a b : ℝ}
  {C : List A → ℝ × X → ℂ} {D : A → X → ℂ}

theorem Data.project (h : Data C D l U x k N b) (hU : Tendsto U l atTop)
    (hb : 0 ≤ b) (ha : a ≤ N*b) (e : I ↪ A) (B : List I → X → ℂ)
    (hc : ∀ w ∈ lost e N, JetRate l U x 0 k a (scaled C w))
    (he : ∀ w ∈ short I N, JetRate l U x 0 k a (scaled C (w.map e) - B w)) :
    JetRate l U x 0 k a (cut 1 (C []) - ∑ w ∈ short I N, B w * (w.map (D ∘ e)).prod) := by
  let G := JetRate.grade l U hU x 0 k
  have ht := project_words e N G D (scaled C) B (fun i => (h.small i).weaken hb) hc he
  have he' := G.add ((Data.taylor C D h hU).weaken ha) ht
  rw [sub_add_sub_cancel] at he'
  exact he'

end TrialSegment

namespace Spectrum
open TrialSegment
variable {I R : Type*} {X : Type} [Fintype I] [DecidableEq I] [CommRing R] (S : Spectrum 1)
variable (r : R → X → ℂ) (Z : X → ℂ) (κ : ℝ)
  (J : Matrix I I R) (B : I → List I → Series 1 R)

def modelCoeff (i : I) (w : List I) : X → ℂ :=
  linear (fun j => r (J i j)) w + S.physical r Z κ (B i w)

theorem physicalModel_eq (D : I → X → ℂ) (i : I) {N : ℕ} (hN : 1 < N) :
    S.physicalModel r Z κ J B (short I N) D i =
      ∑ w ∈ short I N, S.modelCoeff r Z κ J B i w * (w.map D).prod := by
  simp only [physicalModel,modelCoeff,add_mul,Finset.sum_add_distrib,linear_sum _ _ hN]

end Spectrum
end Hilbert16.Flags
