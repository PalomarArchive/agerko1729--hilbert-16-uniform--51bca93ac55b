module

public import Hilbert16.Flags.AnalyticSubstitution
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

/-!
# The common argument box and a coarse positive rate

Uniform convergence to a moving compact range on the band
suffices. The least positive current exponent gives the needed
decay of increments and their jets.
-/

noncomputable section
open Filter Function Topology Set Metric
namespace Hilbert16.Flags
open TrialSegment JetRate Implicit
variable {ι : Type*} {X I : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [Fintype I] [DecidableEq I] {l : Filter ι} {U : ι → ℝ} {x : ι → X} {k : ℕ} {b : ℝ}

theorem JetRate.small {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y}
    (h : JetRate l U x 0 k b f) (hU : Tendsto U l atTop) (hb : 0 < b) :
    Tendsto (f ∘ x) l (𝓝 0) := by
  refine squeeze_zero_norm' (h.value (b/2) (half_lt_self hb)) ?_
  exact Real.tendsto_exp_atBot.comp (hU.const_mul_atTop_of_neg (neg_neg_of_pos (half_pos hb)))

theorem JetRate.pi {f : X → I → ℂ} (hU : Tendsto U l atTop)
    (h : ∀ j, JetRate l U x 0 k b (fun z => f z j)) : JetRate l U x 0 k b f := by
  let g := fun (i : I) (z : X) => (Pi.single i (f z i) : I → ℂ)
  have he : (∑ i, g i) = f := by
    funext z
    rw [Finset.sum_apply]
    exact Finset.univ_sum_single _
  have hb (i) : JetRate l U x 0 k b (g i) :=
    (h i).linear hU (ContinuousLinearMap.single ℝ (fun _ : I => ℂ) i)
  have H (V : Finset I) : JetRate l U x 0 k b (∑ i ∈ V, g i) := by
    induction V using Finset.induction with
    | empty => rw [Finset.sum_empty]; exact JetRate.zero
    | insert i V hi ih => rw [Finset.sum_insert hi]; exact (hb i).add ih hU
  exact he ▸ H Finset.univ

omit [DecidableEq I] in
theorem TrialSegment.common_box {Ω K : Set (I → ℂ)} {H : (I → ℂ) → ℂ}
    {c d : X → I → ℂ} {v : ι → I → ℂ} (hU : Tendsto U l atTop)
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hs : K ⊆ Ω) (hH : AnalyticOnNhd ℂ H Ω)
    (hv : ∀ᶠ i in l, v i ∈ K) (hconv : Tendsto (fun i => c (x i) - v i) l (𝓝 0))
    (hc : ∀ᶠ i in l, ContDiffAt ℝ (↑(k+1)) c (x i))
    (hd : ∀ᶠ i in l, ContDiffAt ℝ (↑(k+1)) d (x i))
    (h₀ : JetRate l U x 0 k 0 c) (hb : 0 < b) (h₁ : JetRate l U x 0 k b d) :
    CompactBox H c d l U x k b := by
  obtain ⟨δ,hδ,ht⟩ := hK.exists_cthickening_subset_open hΩ hs
  refine ⟨⟨cthickening δ K,hK.cthickening,hH.mono ht,?_⟩,hc,hd,h₀,h₁,hb⟩
  apply eventually_prod_principal_iff.mpr
  filter_upwards [hv,hconv.eventually (ball_mem_nhds _ (half_pos hδ)),
    (h₁.small hU hb).eventually (ball_mem_nhds _ (half_pos hδ))] with i hi hc hd
  simp only [dist_zero_right,Function.comp_apply] at hc hd
  intro t ht
  apply mem_cthickening_of_dist_le _ _ δ K hi
  rw [dist_eq_norm]
  change ‖c (x i) + t • d (x i) - v i‖ ≤ δ
  have he : c (x i) + t • d (x i) - v i = (c (x i) - v i) + t • d (x i) := by abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
  linarith [mul_le_of_le_one_left (norm_nonneg (d (x i))) ht.2]

namespace Spectrum
variable {R : Type*} [CommRing R] (S : Spectrum 1) (hU : Tendsto U l atTop)
  {φ : R →+* BandGerm l x} {r : R → X → ℂ} {κ a : ℝ} {Z : X → ℂ}

include hU in
theorem physical_bound {Y : Series 1 R} (hr : ∀ u, toBand l x (r u) = φ u)
    (hz : JetRate l U x 0 k 0 Z) (he : ∀ᶠ i in l, (Z (x i)).re = U i)
    (hi : ∀ p ∈ S.below κ, JetRate l U x 0 k 0 (r (Y.coeff p)))
    (hp : ∀ p ∈ S.below κ, Y.coeff p ≠ 0 → b ≤ p.head) :
    JetRate l U x 0 k b (S.physical r Z κ Y) := by
  let G := bandGrade hU x 0 k
  apply (bandGrade_iff hU).mp
  rw [S.toBand_physical r Z hr,value_eq]
  apply G.sum
  intro p hmem
  by_cases h : Y.coeff p = 0
  · simpa [h] using G.zero b
  · have hc : G.holds 0 (φ (Y.coeff p)) := ⟨_,hr _,hi p hmem⟩
    exact G.weaken (G.left hc (frozen_bound hU hz he p)) (hp p hmem h)

include hU in
theorem increment_bound (Y : I → Series 1 R) (d : X → I → ℂ) (hr : ∀ u, toBand l x (r u) = φ u)
    (hz : JetRate l U x 0 k 0 Z) (he : ∀ᶠ i in l, (Z (x i)).re = U i)
    (hi : ∀ j, ∀ p ∈ S.below κ, JetRate l U x 0 k 0 (r ((Y j).coeff p)))
    (hy : ∀ i, (Y i).Positive)
    (hd : ∀ i, JetRate l U x 0 k a ((fun z => d z i) - S.physical r Z κ (Y i)))
    (hgap : ∀ p ∈ S.M, 0 < p → b ≤ p.head) (ha : b ≤ a) : JetRate l U x 0 k b d := by
  let G := JetRate.grade l U hU x 0 k
  apply JetRate.pi hU
  intro i
  have hh := S.physical_bound hU hr hz he (hi i) (fun p hp h =>
    hgap p (S.mem_below.mp hp).1 ((hy i).pos h))
  have H := G.add ((hd i).weaken ha) hh
  rw [sub_add_cancel] at H
  exact H

end Spectrum
end Hilbert16.Flags
