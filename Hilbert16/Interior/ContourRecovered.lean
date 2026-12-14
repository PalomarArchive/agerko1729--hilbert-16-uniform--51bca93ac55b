module

public import Hilbert16.Interior.ContourProfiles
public import Hilbert16.Interior.ContourPosition
public import Hilbert16.Interior.LinkActionOrbit
public import Hilbert16.Transfer.Charts.RealForm

@[expose] public section

/-! # Exact agreement of both factors and both lists of profiles -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour
open Links
abbrev amps (n : ℕ) := Transfer.RealForm.scalar.pi (Fin n)

variable {C : ℝ} {v : Additive.Params} {e : Bool} (h : Admissible e C (realSite v)) {n : ℕ}
    (i : Leg) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
include h ht
namespace Admissible
local notation "y" => Action.params v
local notation "σ" => piece C (realSite v) i
local notation "d" => delta (fraction C v) i
local notation "μ" => mark (fraction C v)

theorem factorG (up : Bool) :
    sign up (chargeG (realSite v) σ (side up t)) = ↑(d * Action.rateG up y (μ up i t)) := by
  rw [chargeG,h.speed_real,h.denom_real up i ht,← Complex.ofReal_div]
  unfold Action.rateG
  cases up <;> simp only [sign,Bool.false_eq_true,↓reduceIte,Additive.slope,← Complex.ofReal_neg,Complex.ofReal_inj] <;>
    simp only [Action.params,div_eq_mul_inv,mul_inv_rev] <;> ring

theorem factorH :
    chargeH (realSite v) σ t = ↑(d*Action.length v * Action.rateH y (μ true i t)) := by
  have he := h.loc_real true i ht
  have hv := h.denom_real true i ht
  simp only [side,Interior.side,↓reduceIte] at he hv
  rw [chargeH,position,h.speed_real,he,hv,← Complex.ofReal_div,← Complex.ofReal_mul,Complex.ofReal_inj,
    Action.atTime,mul_div_mul_left _ _ h.strict_real.pos.ne',Action.rateH,mul_comm (Action.length v)]

theorem valuesG (E : Profile n) (up : Bool) (a : Amplitudes n) :
    Contour.slow E up (realSite v) ((amps n).toC a) (clock (realSite v) σ (side up t)) =
      (amps n).toC (Action.values E up (Action.weights E up) a y (μ up i t)) := by
  funext j
  rw [Contour.slow,h.power_real up i ht]
  exact (Complex.ofReal_mul _ _).symm

theorem valuesH (E : Profile n) (β a : Amplitudes n) :
    Contour.fast E β (realSite v) σ ((amps n).toC a) t =
      (amps n).toC (Action.values E true β ((Action.four E).val a (Action.length v) (μ true i t)) y (μ true i t)) := by
  funext j
  have hd := h.dist_real true (E.endAt j) i t
  have hp := h.power_real true i ht (E.endAt j) (β j)
  simp only [side,↓reduceIte] at hd hp
  rw [Contour.fast,layer,hd,hp]
  change (↑(a j):ℂ)*(_*_) = ↑(a j * Interior.layer (E.endAt j) (4*E.r j) (Action.length v) (μ true i t) *
    Action.power (E.endAt j) (β j) y (Interior.side true (μ true i t)))
  simp only [Interior.layer,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_neg,mul_assoc,neg_mul,
    Interior.side,↓reduceIte]

end Admissible
end Hilbert16.Interior.Contour

