module

public import Hilbert16.Insertion.FiniteRatio

@[expose] public section

/-! Propagate a power bound from hits to slices using relative
monomial order. No comparison of either absolute size on the two
sets of inputs is required. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination.Chart
variable {B : Chart} {f : B.Scalar}

theorem Monomial.slice_unit (h : B.Monomial f) : ∀ᶠ q in B.box.slices, f (B.box.slice q) ≠ 0 := by
  obtain ⟨a,c,hc,ht⟩ := h
  exact (ht.eventually_ne hc).mono fun _ hi => (div_ne_zero_iff.mp hi).1

structure Radius (B : Chart) where
  w : B.Scalar
  monomial : B.Monomial w
  small : Tendsto (B.values w) atTop (𝓝 0)

namespace Radius
variable (L : B.Radius)

def domain : Floor B.box.slices :=
  ⟨fun q => |L.w (B.box.slice q)|,L.monomial.slice_unit.mono fun _ h => abs_pos.mpr h,
    by simpa only [abs_zero,comp_apply] using (L.monomial.slice_limit L.small).abs⟩

def floor : HitFloor := L.domain.pull (tendsto_id.prodMk B.box.hy)

theorem power (h : B.Monomial f) {c : ℝ} (hc : 0 < c) {k : ℕ}
    (hh : ∀ᶠ i in atTop, c * L.floor.r i ^ k ≤ |B.values f i|) :
    ∀ᶠ q in B.box.slices, L.domain.r q ^ (k+1) ≤ |f (B.box.slice q)| := by
  have ht : Tendsto (B.values (L.w^(k+1) / f)) atTop (𝓝 0) := by
    have hr : Tendsto (fun i => L.floor.r i / c) atTop (𝓝 0) := by
      simpa only [zero_div] using L.floor.zero.div_const c
    apply squeeze_zero_norm' _ hr
    filter_upwards [hh,L.floor.pos] with i hi hp
    change |L.w (B.box.atHit i)^(k+1) / B.values f i| ≤ _
    rw [abs_div,abs_pow]
    change L.floor.r i^(k+1) / |B.values f i| ≤ _
    calc
      _ ≤ L.floor.r i^(k+1) / (c * L.floor.r i^k) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hi
      _ = _ := by rw [pow_succ]; field_simp
  have hs := ((L.monomial.pow (k+1)).div h).slice_limit ht
  filter_upwards [hs.abs.eventually (eventually_le_nhds (by norm_num : |(0:ℝ)| < 1)),h.slice_unit] with q hq he
  simp only [comp_apply,Pi.div_apply,Pi.pow_apply,abs_div,abs_pow,div_le_iff₀ (abs_pos.mpr he),one_mul] at hq
  exact hq

theorem visible (h : B.Monomial f) (hh : L.floor.Visible (B.values f)) :
    L.domain.Visible (f ∘ B.box.slice) := by
  obtain ⟨k,c,hc,hh⟩ := hh
  exact ⟨k+1,1,one_pos,(L.power h hc hh).mono fun _ he => by rw [one_mul]; exact he⟩

end Radius
end Hilbert16.Elimination.Chart
