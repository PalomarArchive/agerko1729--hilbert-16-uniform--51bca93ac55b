module

public import Hilbert16.Interior.LinkTwinShort
public import Hilbert16.Interior.LinkTwinRoom

@[expose] public section

/-! # Local solution and the one-rate transfer on each annulus slice -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Interior.Links.Twin
open Dulac TwoClock
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {m n : ℕ} (D : Cone m n) (f : Arg Q m n → ℝ) {p : Q}

def state (t : ℝ) (x : Point Q m n) := solution (D.kernel.field f) x t
def data (u d : ℝ) (x : Point Q m n) : Param (Relax.Coord Q m) n :=
  ((x.1.1.1,D.slow.cut x.1.1.2 x.1.2.2 u d,d*W x),D.fast.cut x.1.2.1 x.1.2.2 u d,state D f u x)

variable {D f} (U : Units D) {ha : Enough U 0}

theorem motion (ha : Enough U 0) {x : Point Q m n} (hv : x ∈ valid (D.kernel.field f))
    (u d t : ℝ) (ht : u+d*t ∈ Time) :
    HasDerivAt (fun t => state D f (u+d*t) x)
      (pure (primary U ha) (kernel f D) (d*L x) (data D f u d x) t (state D f (u+d*t) x)) t := by
  have he := ((solves hv).2 _ ht).1
  refine (he.comp t (((hasDerivAt_id' t).const_mul d).const_add u)).congr_deriv ?_
  simp only [pure,data,state,kernel,primary,Residual.field,Cone.kernel,Rates.val_zero,
    Rates.product,Rates.ignore D.slow (fun i => (U.pure i).1) _ (d*L x),zero_mul,sub_zero]
  rw [show L x = x.1.2.2.1 from rfl,show W x = x.1.2.2.2 from rfl,
    D.slow.val_cut,D.fast.val_cut]
  ring

theorem stage (H : Short U f p ha) {x : Point Q m n} {r : ℝ} (h : Good D f r x) (hr : r ≤ H.ε)
    {u d : ℝ} (hd : 0 < d) (hu : u ∈ Time) (hv : u+d ∈ Time)
    (hw : |d*W x| ≤ H.ε) (hl : H.threshold < d*L x) (hp : dist x.1.1.1 p ≤ H.ε) (hb : ‖x.1.2.1‖ ≤ H.ε) :
    dist (data D f u d x) ((p,0,0),0,0) ≤ H.ε ∧
      H.endpoint (d*L x) (data D f u d x) = state D f (u+d) x := by
  have hy : dist (data D f u d x) ((p,0,0),0,0) ≤ H.ε := small_param.mpr
    ⟨small_param.mpr ⟨hp,(D.slow.bound_cut hu hv h.slow).trans hr,hw⟩,
      D.fast.bound_cut hu hv (fun _ ht => (D.fast.norm_bound ht h.fast).trans hb),(h.state u hu).trans hr⟩
  have ht t (ht : t ∈ Time) := Relax.inside hu hv hd.le ht
  refine ⟨hy,?_⟩
  have he := H.read hl hy (z := fun t => state D f (u+d*t) x) (by simp [data])
    (fun t h₁ => ⟨(h.state _ (ht _ h₁)).trans hr,motion U ha h.valid u d t (ht _ h₁)⟩)
  simpa only [mul_one] using he

end Hilbert16.Interior.Links.Twin
