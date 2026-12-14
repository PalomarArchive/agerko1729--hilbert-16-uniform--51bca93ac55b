module

public import Hilbert16.Elimination.LargeRatio

@[expose] public section

/-! If the first coefficient is a unit, the original centre chart suffices. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Elimination.Box.Axis
open Flags
variable {B D : Box} {F : B.Scalar} {A : B.Axis} {m : ℕ} {C : A.Contacts F m}
  {n : ℕ} {W : Scales A.rest n}

def immediate (T : W.First C.H) (hc : T.coeff A.rest.b ≠ 0) : CentreImage C A.rest where
  σ := id
  inc := strictMono_id
  forward := id
  hit := Eventually.of_forall fun _ => rfl
  large := A.rest.slice_limit _
  n := n
  scales := W
  first := T
  regular := hc

namespace CentreImage
variable (R : CentreImage C D)

theorem escapes_mass (h : R.Escapes) : Tendsto (fun i =>
    C.H (A.rest.atHit (R.σ i)) / (A.w F m (R.σ i))^(2*m.factorial)) atTop (𝓝 0) := by
  have he := R.unit_ratio.mul (h.relative.pow (2*m.factorial))
  rw [zero_pow (by positivity),mul_zero] at he
  refine he.congr' (Eventually.of_forall fun i => ?_)
  have hn : R.widths i ≠ 0 := (R.width_pos _).ne'
  rw [div_pow,div_mul_div_cancel₀ (pow_ne_zero _ hn)]
  rfl

theorem immediate_lift (V : R.BoundedLift) (T : W.First C.H) (hc : T.coeff A.rest.b ≠ 0) :
    Nonempty (immediate T hc).BoundedLift := by
  let I := immediate T hc
  rcases I.alternatives with h | h
  · exact h
  let σ := R.σ ∘ V.φ
  have ht := (I.escapes_mass h).comp (R.inc.comp V.inc).tendsto_atTop
  have hh := ht.mul (V.lim.pow (2*m.factorial))
  rw [zero_mul] at hh
  have hz : Tendsto (fun i => C.H (A.rest.atHit (σ i)) / R.widths (V.φ i)^(2*m.factorial)) atTop (𝓝 0) := by
    refine hh.congr' ?_
    have he := (h.comp (R.inc.comp V.inc).tendsto_atTop).eventually_ge_atTop 1
    filter_upwards [he] with i hi
    have hw : A.w F m (σ i) ≠ 0 := by
      intro hw
      change 1 ≤ |A.w F m (σ i) / I.widths (σ i)| at hi
      rw [hw,zero_div,abs_zero] at hi
      exact zero_lt_one.not_ge hi
    change _ / A.w F m (σ i)^_ * (A.w F m (σ i) / R.widths (V.φ i))^_ = _
    rw [div_pow,div_mul_div_cancel₀ (pow_ne_zero _ hw)]
    rfl
  exact (R.positive.ne' (tendsto_nhds_unique (R.unit_ratio.comp V.inc.tendsto_atTop) hz)).elim

end CentreImage
end Hilbert16.Elimination.Box.Axis
