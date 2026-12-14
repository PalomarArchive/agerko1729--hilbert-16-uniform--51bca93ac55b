module

public import Hilbert16.Interior.LinkGauge

@[expose] public section

/-! # Speed of a scalar trajectory in background flow coordinates -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Links.Gauge

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {f : Q × ℝ → ℝ} {p : Q} (H : Gauge f p) {v : Q} {s : ℝ}

def read (v : Q) (b : ℝ) (z : ℝ → ℝ) (t : ℝ) := H.χ ((v,b*t),z t)

theorem motion (b : ℝ) {z : ℝ → ℝ} {a : ℝ}
    (h : H.Good ((v,b*s),z s)) (hz : HasDerivAt z (b*f (v,z s)+a) s) :
    HasDerivAt (H.read v b z) (a/H.jac ((v,b*s),H.read v b z s)) s := by
  let t := fun u => (v,b*u)
  let w := H.read v b z
  have ht : HasDerivAt t (0,b) s := (hasDerivAt_const _ v).prodMk (by
    simpa using (hasDerivAt_id' s).const_mul b)
  have hw : DifferentiableAt ℝ w s :=
    (h.backward.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq s (ht.prodMk hz) rfl).differentiableAt
  have he : (fun u => H.φ (t u,w u)) =ᶠ[𝓝 s] z := (ht.prodMk hz).continuousAt.eventually h.right
  let m := fderiv ℝ H.φ (t s,w s)
  have h₀ : m ((0,1),0) = f (v,z s) :=
    (h.forward.differentiableAt.hasFDerivAt.comp_hasDerivAt (b*s)
      (((hasDerivAt_const _ v).prodMk (hasDerivAt_id' _)).prodMk (hasDerivAt_const _ (w s)))).unique h.derivative
  have hk : m ((0,b),deriv w s) = b*f (v,z s)+a :=
    (h.forward.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq s (ht.prodMk hw.hasDerivAt) rfl).unique
      (hz.congr_of_eventuallyEq he)
  have hi : (((0,b),deriv w s) : Site Q) = b • ((0,1),0) + deriv w s • (0,1) := by ext <;> simp
  rw [hi,map_add,map_smul,map_smul,h₀,smul_eq_mul,smul_eq_mul] at hk
  exact hw.hasDerivAt.congr_deriv ((eq_div_iff h.active).mpr (add_left_cancel hk))

end Hilbert16.Interior.Links.Gauge
