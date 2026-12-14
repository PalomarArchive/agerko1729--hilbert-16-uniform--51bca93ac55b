module

public import Hilbert16.Interior.LinkActionQuick

@[expose] public section

/-! # Exact stage identity for the annular transfer -/

noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Action
open Dulac
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {m n : ℕ} (S : Profile m) (E : Profile n) (β : Amplitudes n)
    (f : KernelArg (Q × Amplitudes m) n → ℝ)

def partH (u d : ℝ) (x : Wide Q m n) : Param (Ordinary Q m) n :=
  ((x.1.1.1,transmit S true (weights S true) x.1.1.2 (Y x) u d,cut (Y x) u d),
    cutH E β x u d,pathH S E β f x u)

theorem slicedH (x : Wide Q m n) {r u d t : ℝ} (h : GoodH S E β f r x)
    (hu : u ∈ Time) (hd : 0 ≤ d) (hv : u+d ∈ Time) (ht : t ∈ Time) :
    HasDerivAt (fun t => pathH S E β f x (u+d*t))
      (pure (four E) (localH S E β f) (d*length x.1.2.2) (partH S E β f u d x) t (pathH S E β f x (u+d*t))) t := by
  have hy : Region (Y x) := h.path.strict.region
  have he := (h.path.normalized.2 _ (Relax.inside hu hv hd ht)).1
  have hs := restrict_profiles S true (weights S true) x.1.1.2 hy hu hd hv ht
  simp only [base,↓reduceIte] at hs
  refine (he.comp t (((hasDerivAt_id' t).const_mul d).const_add u)).congr_deriv ?_
  simp only [layers,localH,pure,partH,hy.restrictH hu.1 hd ht.1,hs,scale_zero,
    quick_cut E β x hy hu hd hv ht,target,pack,fastH]
  unfold Y
  ring

variable [FiniteDimensional ℝ Q] {p : Q} (H : LawH S E β f p)

theorem stageH {x : Wide Q m n} {u d r : ℝ} (h : GoodH S E β f r x) (hr : r ≤ H.ε)
    (hu : u ∈ Time) (hd : 0 ≤ d) (hv : u+d ∈ Time) (hL : H.threshold < d*length x.1.2.2)
    (hp : dist x.1.1.1 p ≤ H.ε) (he : d*(Y x).1 ≤ H.ε) (hs : |(Y x).2| ≤ H.ε) :
    dist (partH S E β f u d x) ((p,0,0),0,0) ≤ H.ε ∧
    H.endpoint (d*length x.1.2.2) (partH S E β f u d x) = pathH S E β f x (u+d) := by
  have hy : dist (partH S E β f u d x) ((p,0,0),0,0) ≤ H.ε := by
    refine small_param.mpr ⟨?_,(sample _ E.endAt h.fast hu hv).trans hr,(h.path.bound _ hu).trans hr⟩
    simp only [partH,Prod.dist_eq,max_le_iff,dist_zero_right]
    exact ⟨hp,(sample _ S.endAt h.slow hu hv).trans hr,size_cut h.path.strict.region hu.1 hd he hs⟩
  refine ⟨hy,?_⟩
  have hh := H.read hL hy (z := fun t => pathH S E β f x (u+d*t)) (by simp [partH])
    (fun t ht => ⟨(h.path.bound _ (Relax.inside hu hv hd ht)).trans hr,slicedH S E β f x h hu hd hv ht⟩)
  simpa only [mul_one] using hh

end Hilbert16.Interior.Links.Action

