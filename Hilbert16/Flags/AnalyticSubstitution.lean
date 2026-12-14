module

public import Hilbert16.Flags.ComposeValue
public import Hilbert16.Flags.HolomorphicWords

@[expose] public section

/-!
# Bounded analytic substitution (Proposition 7.40)

The finite transition through any requested jet order is obtained
by Taylor substitution in the positive increments. A common
compact argument box is sufficient for all outer derivative
bounds. Coefficients are computed before the precision is chosen.
-/

noncomputable section
open Filter Function Topology
namespace Hilbert16.Flags
namespace Grade
variable {I T : Type*} [CommRing T] (G : Grade T) {a : ℝ} {u v t : T}

theorem transfer (ha : 0 ≤ a) (hu : G.holds 0 u) (he : G.holds a (u-v)) :
    G.holds 0 v := by
  simpa only [sub_sub_cancel] using G.sub hu (G.weaken he ha)

theorem trans (hu : G.holds a (u-v)) (hv : G.holds a (v-t)) : G.holds a (u-t) := by
  simpa only [sub_add_sub_cancel] using G.add hu hv

theorem polynomial_diff (W : Finset (List I)) (B C : List I → T) (X Y : I → T)
    (ha : 0 ≤ a) (hB : ∀ w ∈ W, G.holds 0 (B w)) (hX : ∀ i, G.holds 0 (X i))
    (hb : ∀ w ∈ W, G.holds a (B w - C w)) (hx : ∀ i, G.holds a (X i-Y i)) :
    G.holds a ((∑ w ∈ W, B w * (w.map X).prod) - ∑ w ∈ W, C w * (w.map Y).prod) := by
  rw [← Finset.sum_sub_distrib]
  apply G.sum
  intro w hw
  have hY (i) := G.transfer ha (hX i) (hx i)
  have he := G.add (G.left (hB w hw) (G.difference hX hY hx w))
    (G.right (hb w hw) (G.word hY w))
  simpa only [mul_sub,sub_mul,sub_add_sub_cancel] using he

end Grade

namespace Spectrum
open TrialSegment JetRate
variable {ι R : Type*} {X I : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [Fintype I] [DecidableEq I] [CommRing R] (S : Spectrum 1)
variable {l : Filter ι} {U : ι → ℝ} {x : ι → X} (hU : Tendsto U l atTop)
    {φ : R →+* BandGerm l x} {r : R → X → ℂ} (hr : ∀ u, toBand l x (r u) = φ u)
    {κ a b : ℝ} {k N : ℕ} {Z : X → ℂ} {H : (I → ℂ) → ℂ} {c d : X → I → ℂ}
    (C : List I → R) (Y : I → Series 1 R)

include hU hr in
theorem analytic_substitution (hbox : CompactBox H c d l U x k b)
    (hy : ∀ i, S.Increment (Y i)) (hW : S.budget I κ ⊆ short I N)
    (hκ : 0 < κ) (ha : 0 ≤ a) (ha' : a ≤ κ) (hN : a ≤ N*b)
    (hz : JetRate l U x 0 k 0 Z) (he : ∀ᶠ i in l, (Z (x i)).re = U i)
    (hi : ∀ j, ∀ p ∈ S.below κ, JetRate l U x 0 k 0 (r ((Y j).coeff p)))
    (hc : ∀ w ∈ short I N, JetRate l U x 0 k a (analyticCoeff H c w - r (C w)))
    (hd : ∀ i, JetRate l U x 0 k a ((fun z => d z i) - S.physical r Z κ (Y i))) :
    JetRate l U x 0 k a ((fun z => H (c z+d z)) - S.physical r Z κ (S.compose C Y)) := by
  let G := JetRate.grade l U hU x 0 k
  let A := JetRate.bandGrade hU x 0 k
  let W := short I N
  let χ := frozen l x Z
  let D := fun i z => d z i
  let T := fun i => S.physical r Z κ (Y i)
  let B := analyticCoeff H c
  let P := ∑ w ∈ W, r (C w) * (w.map T).prod
  have hB (w : List I) : G.holds 0 (B w) := hbox.coeff hU w
  have hD (i : I) : G.holds 0 (D i) :=
    (hbox.small.weaken hbox.positive.le).linear hU (ContinuousLinearMap.proj i)
  have hP : G.holds a ((fun z => H (c z+d z)) - P) :=
    G.trans ((hbox.taylor hU N).weaken hN)
      (G.polynomial_diff W B (fun w => r (C w)) D T ha (fun w _ => hB w) hD hc hd)
  have hC (w) (hw : w ∈ W) : C w ∈ A.slow φ :=
    ⟨_,hr _,G.transfer ha (hB w) (hc w hw)⟩
  have hE := S.compose_bound Y φ χ A C hy hW hκ (frozen_bound hU hz he)
    hC (fun i p hp => ⟨_,hr _,hi i p hp⟩)
  have hdiff : G.holds κ (P - S.physical r Z κ (S.compose C Y)) := by
    apply (bandGrade_iff hU).mp
    simp only [P,T,map_sub,map_sum,map_mul,map_list_prod,List.map_map,Function.comp_def,hr,
      S.toBand_physical r Z hr]
    exact hE
  exact G.trans hP (G.weaken hdiff ha')

end Spectrum
end Hilbert16.Flags
