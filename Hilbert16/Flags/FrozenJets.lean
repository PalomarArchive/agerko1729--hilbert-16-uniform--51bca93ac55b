module

public import Hilbert16.Flags.FrozenScale

@[expose] public section

/-!
# The comparison in Proposition 7.44 through a finite jet order

The Taylor comparison at the exact root is an input. The residual
at the truncated correction and the accuracy of that correction
are conclusions. The test can vary on arbitrary shrinking domains
specified by the index filter.
-/

noncomputable section
open Filter Function Topology
namespace Hilbert16.Flags.Spectrum
open JetRate Implicit
variable {ι I R : Type*} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [Fintype I] [DecidableEq I] [CommRing R] (S : Spectrum 1)
variable {l : Filter ι} {U : ι → ℝ} {x : ι → X} (hU : Tendsto U l atTop)
  {φ : R →+* BandGerm l x} {χ : Multiplicative (Exponent 1) →* BandGerm l x}
  {κ : ℝ} {k : ℕ} {J : Matrix I I R} {B : I → List I → Series 1 R} {W : Finset (List I)}

theorem bounds_charge (h : S.Bounds (bandGrade hU x 0 k) φ χ κ J B W)
    {ε : ℝ} (he : 0 ≤ ε) : S.Bounds (bandGrade hU x ε k) φ χ κ J B W where
  monomial a := charge_band hU (h.monomial a) he
  jacobian i j := charge_band hU (h.jacobian i j) he
  inverse i j := charge_band hU (h.inverse i j) he
  coefficient i w hw a ha := charge_band hU (h.coefficient i w hw a ha) he

theorem compare_jet_germs (h : S.Regular B) (hW : S.budget I κ ⊆ W) (hJ : IsUnit J.det)
    (hc : S.Bounds (bandGrade hU x 0 k) φ χ κ J B W)
    {D T : I → X → ℂ} (hT : ∀ i, toBand l x (T i) = S.approximation φ χ κ J B i)
    {a b : ℝ} (hb : 0 < b) (ha : a ≤ κ) (hd : ∀ i, JetRate l U x 0 k 0 (D i))
    (hs : ∀ i, Rate l U b (D i ∘ x))
    (hr : ∀ i, (bandGrade hU x 0 k).holds a
      (S.model φ χ κ J B W (fun j => toBand l x (D j)) i)) (i : I) :
    JetRate l U x 0 k a (D i - T i) := by
  apply JetRate.discharge
  intro ε he
  have hd' (j) : (bandGrade hU x ε k).holds (min b ε) (toBand l x (D j)) :=
    ⟨D j,rfl,(hd j).improve (hs j) he.le⟩
  have H := S.compare_frozen h hW hJ (S.bounds_charge hU hc he.le) (lt_min hb he) ha hd'
    (fun j => charge_band hU (hr j) he.le) i
  rw [← hT i,← map_sub] at H
  exact (bandGrade_iff hU).mp H

variable (r : R → X → ℂ) (Z : X → ℂ)

def physical (κ : ℝ) (F : Series 1 R) : X → ℂ :=
  ∑ a ∈ S.below κ, r (F.coeff a) * character Z (.ofAdd a)

def physicalModel (κ : ℝ) (J : Matrix I I R) (B : I → List I → Series 1 R)
    (W : Finset (List I)) (D : I → X → ℂ) (i : I) : X → ℂ :=
  (∑ j, r (J i j) * D j) + ∑ w ∈ W, S.physical r Z κ (B i w) * (w.map D).prod

variable (hφ : ∀ c, toBand l x (r c) = φ c)
include hφ

omit [NormedSpace ℝ X] in
theorem toBand_physical (F : Series 1 R) :
    toBand l x (S.physical r Z κ F) = S.value φ (frozen l x Z) κ F := by
  simp only [physical,map_sum,map_mul,hφ,value_eq]
  rfl

omit [NormedSpace ℝ X] in
theorem toBand_physicalModel (D : I → X → ℂ) (i : I) :
    toBand l x (S.physicalModel r Z κ J B W D i) =
      S.model φ (frozen l x Z) κ J B W (fun j => toBand l x (D j)) i := by
  simp only [physicalModel,map_add,map_sum,map_mul,hφ,S.toBand_physical r Z hφ,
    map_list_prod,List.map_map,Function.comp_def]
  rfl

theorem physical_bounds (hz : JetRate l U x 0 k 0 Z) (he : ∀ᶠ i in l, (Z (x i)).re = U i)
    (hj : ∀ i j, JetRate l U x 0 k 0 (r (J i j)))
    (hj' : ∀ i j, JetRate l U x 0 k 0 (r (J⁻¹ i j)))
    (hc : ∀ i w, w ∈ W → ∀ a ∈ S.below κ, JetRate l U x 0 k 0 (r ((B i w).coeff a))) :
    S.Bounds (bandGrade hU x 0 k) φ (frozen l x Z) κ J B W where
  monomial a := frozen_bound hU hz he a
  jacobian i j := ⟨_,hφ _,hj i j⟩
  inverse i j := ⟨_,hφ _,hj' i j⟩
  coefficient i w hw a ha := ⟨_,hφ _,hc i w hw a ha⟩

theorem compare_physical (h : S.Regular B) (hW : S.budget I κ ⊆ W) (hJ : IsUnit J.det)
    (hc : S.Bounds (bandGrade hU x 0 k) φ (frozen l x Z) κ J B W)
    {D : I → X → ℂ} {a b : ℝ} (hb : 0 < b) (ha : a ≤ κ)
    (hd : ∀ i, JetRate l U x 0 k 0 (D i)) (hs : ∀ i, Rate l U b (D i ∘ x))
    (hr : ∀ i, JetRate l U x 0 k a (S.physicalModel r Z κ J B W D i)) (i : I) :
    JetRate l U x 0 k a (D i - S.physical r Z κ (S.implicitRoot J B i)) := by
  exact S.compare_jet_germs hU h hW hJ hc (fun j => S.toBand_physical r Z hφ _) hb ha hd hs
    (fun j => ⟨_,S.toBand_physicalModel r Z hφ D j,hr j⟩) i

theorem residual_physical (h : S.Regular B) (hW : S.budget I κ ⊆ W) (hJ : IsUnit J.det)
    (hc : S.Bounds (bandGrade hU x 0 k) φ (frozen l x Z) κ J B W) (i : I) :
    JetRate l U x 0 k κ
      (S.physicalModel r Z κ J B W (fun j => S.physical r Z κ (S.implicitRoot J B j)) i) := by
  apply (bandGrade_iff hU).mp
  rw [S.toBand_physicalModel r Z hφ]
  simp only [S.toBand_physical r Z hφ]
  exact S.model_bound h hW hJ hc i

end Hilbert16.Flags.Spectrum
