module

public import Hilbert16.Flags.CompactJets
public import Hilbert16.Flags.ComplexWords
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

@[expose] public section

/-!
# Analytic operations on the common compact argument box
-/

noncomputable section
open Filter Function Set Topology
namespace Hilbert16.Flags.TrialSegment
open Implicit
variable {I : Type} [Fintype I] [DecidableEq I]

def holoWord (H : (I → ℂ) → ℂ) : List I → (I → ℂ) → ℂ
  | [] => H
  | i :: w => fun v => fderiv ℂ (holoWord H w) v (Pi.single i 1)

theorem analytic_word {H : (I → ℂ) → ℂ} {v : I → ℂ} (h : AnalyticAt ℂ H v) (w : List I) :
    AnalyticAt ℂ (holoWord H w) v := by
  induction w with
  | nil => exact h
  | cons i w ih => exact AnalyticGerm.analytic_direction ih _

theorem complex_apply (F : (I → ℂ) →L[ℂ] ℂ) (v : I → ℂ) :
    F v = ∑ j, F (Pi.single j 1) * v j := by
  conv_lhs => rw [← Finset.univ_sum_single v,map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have he : Pi.single j (v j) = v j • (Pi.single j 1 : I → ℂ) := by
    rw [← Pi.single_smul,smul_eq_mul,mul_one]
  rw [he,map_smul,smul_eq_mul,mul_comm]

variable {ι : Type*} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {l : Filter ι} {U : ι → ℝ} {x : ι → X} {k N : ℕ} {b : ℝ}
  {H : (I → ℂ) → ℂ} {c d : X → I → ℂ}

def holoAlong (H : (I → ℂ) → ℂ) (c d : X → I → ℂ) (w : List I) :=
  holoWord H w ∘ segment c d

theorem holoAlong_deriv (w : List I) (p : ℝ × X)
    (h : AnalyticAt ℂ H (segment c d p))
    (hg : DifferentiableAt ℝ (holoAlong H c d w) p) :
    dt (holoAlong H c d w) p =
      (∑ i, holoAlong H c d (i :: w) * constantAlong (fun z => d z i)) p := by
  have hd : HasDerivAt (fun t => segment c d (t,p.2)) (d p.2) p.1 := by
    have hh := ((hasDerivAt_id p.1).smul_const (d p.2)).const_add (c p.2)
    rw [one_smul] at hh
    exact hh
  have HH := ((analytic_word h w).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
    p.1 hd
  rw [(hasDerivAt hg).unique HH,Finset.sum_apply]
  exact complex_apply _ _

omit [DecidableEq I] in
theorem segment_smooth (hc : ∀ᶠ i in l, ContDiffAt ℝ k c (x i))
    (hd : ∀ᶠ i in l, ContDiffAt ℝ k d (x i)) : Smooth l x k (segment c d) := by
  filter_upwards [tendsto_fst.eventually hc,tendsto_fst.eventually hd] with p hc hd
  exact (hc.comp (sample x p) contDiffAt_snd).add
    (contDiffAt_fst.smul (hd.comp (sample x p) contDiffAt_snd))

omit [DecidableEq I] in
theorem segment_bound (hU : Tendsto U l atTop) (hc : JetRate l U x 0 k 0 c)
    (hd : JetRate l U x 0 k 0 d) : Bounds l U x k 0 (segment c d) := by
  have hu : Tendsto (U ∘ Prod.fst) (zone l) atTop := hU.comp tendsto_fst
  have ht : Bounds l U x k 0 Prod.fst := by
    apply JetRate.clm hu (ContinuousLinearMap.fst ℝ ℝ X)
    apply Rate.bounded hu (B := 1)
    apply eventually_prod_principal_iff.mpr
    exact Eventually.of_forall fun _ t ht => by
      change ‖t‖ ≤ 1
      rw [Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact ht.2
  have H := JetRate.bilin ht (constantAlong_bound hU hd) hu (ContinuousLinearMap.lsmul ℝ ℝ)
  rw [add_zero] at H
  exact JetRate.add (constantAlong_bound hU hc) H hu

structure CompactBox (H : (I → ℂ) → ℂ) (c d : X → I → ℂ) (l : Filter ι)
    (U : ι → ℝ) (x : ι → X) (k : ℕ) (b : ℝ) : Prop where
  compact : ∃ K, IsCompact K ∧ AnalyticOnNhd ℂ H K ∧
    ∀ᶠ i in zone l, segment c d (sample x i) ∈ K
  center : ∀ᶠ i in l, ContDiffAt ℝ (↑(k+1)) c (x i)
  increment : ∀ᶠ i in l, ContDiffAt ℝ (↑(k+1)) d (x i)
  slow : JetRate l U x 0 k 0 c
  small : JetRate l U x 0 k b d
  positive : 0 < b

theorem CompactBox.smooth (h : CompactBox H c d l U x k b) (w : List I) :
    Smooth l x (k+1) (holoAlong H c d w) := by
  obtain ⟨K,_,hH,hK⟩ := h.compact
  filter_upwards [segment_smooth h.center h.increment,hK] with i hi hj
  exact ((analytic_word (hH _ hj) w).restrictScalars (𝕜 := ℝ)).contDiffAt.comp _ hi

theorem CompactBox.bound (h : CompactBox H c d l U x k b) (hU : Tendsto U l atTop) (w : List I) :
    Bounds l U x k 0 (holoAlong H c d w) := by
  obtain ⟨K,hc,hH,hK⟩ := h.compact
  have hu : Tendsto (U ∘ Prod.fst) (zone l) atTop := hU.comp tendsto_fst
  have hh := segment_bound hU h.slow (h.small.weaken h.positive.le)
  apply JetRate.compose hu hh
  exact JetRate.compact hu hc hK fun v hv => (analytic_word (hH v hv) w).restrictScalars

theorem CompactBox.data (h : CompactBox H c d l U x k b) (hU : Tendsto U l atTop) (N : ℕ) :
    Data (holoAlong H c d) (fun i z => d z i) l U x k N b where
  smooth w _ := h.smooth w
  directions i := by
    filter_upwards [tendsto_fst.eventually h.increment] with p hp
    exact (ContinuousLinearMap.proj i).contDiff.contDiffAt.comp _
      (hp.comp (sample x p) contDiffAt_snd)
  derivative w _ := by
    obtain ⟨K,_,hH,hK⟩ := h.compact
    filter_upwards [segment_smooth h.center h.increment,hK,(h.smooth w).near] with i hi hj hk
    filter_upwards [hi.continuousAt.eventually (hH _ hj).eventually_analyticAt,hk] with p hp hq
    exact holoAlong_deriv w p hp hq
  last w _ := h.bound hU w
  small i := h.small.linear hU (ContinuousLinearMap.proj i)

def analyticCoeff (H : (I → ℂ) → ℂ) (c : X → I → ℂ) (w : List I) : X → ℂ :=
  fun z => (w.length.factorial : ℂ)⁻¹ * holoWord H w (c z)

omit [Fintype I] [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem scaled_holoAlong (w : List I) :
    scaled (holoAlong H c d) w = analyticCoeff H c w := by
  funext z
  simp [scaled,holoAlong,analyticCoeff,segment]

theorem CompactBox.coeff (h : CompactBox H c d l U x k b) (hU : Tendsto U l atTop) (w : List I) :
    JetRate l U x 0 k 0 (analyticCoeff H c w) := by
  rw [← scaled_holoAlong (d := d) w]
  exact ((h.bound hU w).restrict hU ⟨le_rfl,zero_le_one⟩).linear hU
    (ContinuousLinearMap.mul ℝ ℂ (w.length.factorial : ℂ)⁻¹)

theorem CompactBox.taylor (h : CompactBox H c d l U x k b) (hU : Tendsto U l atTop) (N : ℕ) :
    JetRate l U x 0 k (N*b) ((fun z => H (c z+d z)) -
      ∑ w ∈ short I N, analyticCoeff H c w * (w.map (fun i z => d z i)).prod) := by
  have h₁ := Data.taylor _ _ (h.data hU N) hU
  have he : cut 1 (holoAlong H c d []) = fun z => H (c z+d z) := by
    funext z
    simp [cut,holoAlong,holoWord,segment]
  simpa only [he,scaled_holoAlong] using h₁

end Hilbert16.Flags.TrialSegment
