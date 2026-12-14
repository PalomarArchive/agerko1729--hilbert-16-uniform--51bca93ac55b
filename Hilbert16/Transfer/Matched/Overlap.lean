module

public import Hilbert16.Transfer.Matched.Radial
public import Hilbert16.Transfer.Matched.RootLimit

@[expose] public section

/-! Agreement of leading root coefficients on the overlap. -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour
variable {e : Bool} {C d κ : ℝ}

open Transfer.Sector.Root
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] {p : P} {n : ℕ} {E : Profile n}
  {up : Bool} {U : Mesh (Fin n)} {f : Phase P (Amps n) → ℂ} {R : ℝ} {x : Input P n}

def walkG (q₀ : Option ℂ) (y : Phase P (Amps n)) (t : ℝ) : Input P n := (y.1,y.2.1,ray q₀ y.2.2 t)

namespace Anchor
variable {q₀ : Option ℂ} {b : ℝ} {y : Phase P (Amps n)} {a : ℂ} {F : Source U p f}
  (h : Anchor e b q₀) (hb : 8 ≤ b) (hc : 0 < C) (hd : ‖y.2.2‖<width)
  (hm : Assigned E up U) (hp : y∈F.J) (ha : ‖y.2.1‖*widthG E ≤ F.T.span)
include h hb hc hd hm hp ha

lemma regularG (hr : R ≤ F.D.r) :
    ∀ᶠ t in atTop,Regular F E up e C R (level q₀ y.2.2 t) (walkG q₀ y t) := by
  filter_upwards [h.track (by linarith) hc hd,h.data (ξ:=y.2.2),(h.escapes (ξ:=y.2.2)).approach.grows.eventually_ge_atTop 1]
    with t ht hg hu
  exact ⟨hm,ht,hb.trans_lt hg.1,hp,ha,hr,hu,le_mul_of_one_le_left (norm_nonneg _) (by norm_num)⟩

theorem nearG (out : Bool) : Transfer.Sector.LogCircle.Near (cspot F e q₀ y out) := by
  have ht := h.regularG hb hc hd hm hp ha le_rfl
  have B := h.focus (d:=1) (by simpa using hb) U.pos (h.track (by linarith) hc hd)
  exact B.nearG (x:=walkG q₀ y) h.escapes ht tendsto_const_nhds hp out

variable (hr : R ≤ F.D.r/8) (hs : Transfers (G C E up f R) C b d p)
    (hp' : dist y.1 p < d) (ha' : ‖y.2.1‖ < d) (hu : ‖a‖ < d) (hv : ‖a‖ ≤ R)
include hr hs hp' ha' hu hv

theorem limitG : Tendsto (fun t => (G C E up f R).finish (walkG q₀ y t,a)) atTop (𝓝 (ccoeffG F up e q₀ y a 0)) := by
  have ht := h.regularG hb hc hd hm hp ha (R:=R) (by linarith [F.D.pos])
  have B := h.focus (d:=1) (by simpa using hb) U.pos (h.track (by linarith) hc hd)
  refine B.root (x:=walkG q₀ y) (a:=fun _ => a) h.escapes ht tendsto_const_nhds hp hr ?_ a
  filter_upwards [ht,h.data (ξ:=y.2.2)] with t ht hg
  exact ⟨hs e _ ⟨ht.track,hg.1,hp',ha'⟩ hu,hv⟩

theorem agreeG {e' : Bool} (h' : Anchor e' b q₀) : ccoeffG F up e q₀ y a 0 = ccoeffG F up e' q₀ y a 0 :=
  tendsto_nhds_unique (h.limitG hb hc hd hm hp ha hr hs hp' ha' hu hv)
    (h'.limitG hb hc hd hm hp ha hr hs hp' ha' hu hv)

end Anchor
end Hilbert16.Interior.Contour

