module

public import Hilbert16.Flags.Differentiate.Read
public import Hilbert16.Flags.HolomorphicWords
public import Hilbert16.Flags.FeedLimit

@[expose] public section

/-! Iterate ordinary directional derivatives along a real
line. On the analytic locus they are holomorphic derivatives
in the reconstructed independent ordinary coordinates. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped Classical ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n q : ℕ} {L : Layout f l n}
  {M A : ℝ} {y : ι → ℝ} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {J : Set (ι→ℂ)}
  {i : Fin (n+1)} {F : Point n (ι→ℂ) → ℂ} {D E : Tree n (ι→ℂ) q} {h : q ≤ n+1}

open TrialSegment Response

theorem differentiatedTree_center (v : Point n (ι→ℂ)) (hl : D.Legal J) :
    (L.differentiatedTree bg v D h).centerValue = fun z => fderiv ℂ D.centerValue z v.2 := by
  induction q with
  | zero => cases D; rfl
  | succ q ih =>
    rw [Tree.centerValue,differentiatedTree_next]
    change _ = fun z => fderiv ℂ (D.next 0).centerValue z v.2
    split
    · rw [speedBranch,ite_eq_left rfl]
      exact ih (hl.unroll.2 0)
    rename_i hn
    rw [hl.unroll.1 _ hn,Tree.center_zero]
    ext; simp

variable (L bg)
def ordinaryTrace (F : Point n (ι→ℂ) → ℂ) (w : Point n (ι→ℂ)) (z : ι→ℂ) := F (L.rebuild bg (w.1,z))

theorem sense_trace (v : ι→ℂ) (w : Point n (ι→ℂ)) (z : ι→ℂ)
    (hf : DifferentiableAt ℂ (L.ordinaryTrace bg F w) z) :
    L.ordinaryTrace bg (sense L bg (0,v) F) w z = fderiv ℂ (L.ordinaryTrace bg F w) z v := by
  let W := L.rebuild bg (w.1,z)
  have he (t : ℝ) : L.rebuild bg (W+t • (0,v)) = L.rebuild bg (w.1,z+t • v) := by
    refine (L.rebuild_balanced _ _).unique (L.rebuild_balanced _ _) rfl fun j hj => ?_
    simp [rebuild,W,L.regenerated_free bg hj]
  change deriv (fun t : ℝ => F (L.rebuild bg (W+t • (0,v)))) 0 = _
  simp_rw [he]
  have ht : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add z
  exact ((hf.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 ht (by simp)).deriv

variable [DecidableEq ι]
def partialTree (D : Tree n (ι→ℂ) q) (h : q ≤ n+1) : List ι → Tree n (ι→ℂ) q
  | [] => D
  | i::u => L.differentiatedTree bg (0,Pi.single i 1) (partialTree D h u) h

variable {L bg}
theorem partialTree_legal (hg : ∀ i,L.dep i → AnalyticOnNhd ℂ (bg i) J) (hd : D.Legal J) (u : List ι) :
    (L.partialTree bg D h u).Legal J := by
  induction u with
  | nil => exact hd
  | cons i u ih => exact L.differentiatedTree_legal bg _ h hg ih

theorem partialTree_clean (hd : D.Clean) (u : List ι) : (L.partialTree bg D h u).Clean := by
  induction u with
  | nil => exact hd
  | cons i u ih => exact L.differentiatedTree_clean bg _ h ih

theorem partialTree_center (hg : ∀ i,L.dep i → AnalyticOnNhd ℂ (bg i) J) (hd : D.Legal J) (u : List ι) :
    (L.partialTree bg D h u).centerValue = holoWord D.centerValue u := by
  induction u with
  | nil => rfl
  | cons i u ih => rw [partialTree,differentiatedTree_center _ (partialTree_legal hg hd u),ih];rfl

theorem partialTree_trace {D : Tree n (ι→ℂ) (q+1)} {h : q+1 ≤ n+1} {z : ι→ℂ}
    {w : Point n (ι→ℂ)} (hf : AnalyticAt ℂ (L.ordinaryTrace bg D.root w) z) (u : List ι) :
    L.ordinaryTrace bg (L.partialTree bg D h u).root w =ᶠ[𝓝 z] holoWord (L.ordinaryTrace bg D.root w) u := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    rw [partialTree,differentiatedTree_root]
    filter_upwards [ih.eventuallyEq_nhds,(analytic_word hf u).eventually_analyticAt] with z he hz
    rw [L.sense_trace bg _ _ _ (hz.differentiableAt.congr_of_eventuallyEq he),he.fderiv_eq]
    rfl

end Hilbert16.Flags.Layout
