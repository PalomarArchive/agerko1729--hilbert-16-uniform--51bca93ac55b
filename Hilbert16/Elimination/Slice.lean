module

public import Hilbert16.Elimination.Correction
public import Hilbert16.Elimination.DividedBound

@[expose] public section

/-!
# Re-expansion on slices with free inputs fixed at the hits (§8.89)

The reference parameters and widths may depend on the hit
number and on every ordinary variable except the rescaling
coordinate. The calibrated map need not be a product.
-/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination.Box
variable {D : Box}

def slice (D : Box) (q : ℕ × D.Y) := (D.x q.1,q.2)

theorem slice_limit (y : D.Y) : Tendsto D.slice (atTop ×ˢ 𝓝 y) (D.free ×ˢ 𝓝 y) :=
  (D.hx.comp tendsto_fst).prodMk tendsto_snd

theorem bounded_slice {G : D.Scalar} {M : ℝ}
    (h : ∀ᶠ q in atTop ×ˢ 𝓝 D.b, |G (D.slice q)| ≤ M) : D.BoundedValues G := by
  obtain ⟨U,hU,V,hV,h⟩ := mem_prod_iff.mp h
  filter_upwards [hV] with y hy
  refine ⟨M,?_⟩
  filter_upwards [hU] with i hi
  exact h (a := (i,y)) ⟨hi,hy⟩

namespace Axis
variable {B : Box} {F : B.Scalar} {A : B.Axis} {m : ℕ} {C : A.Contacts F m}
  {R : Calibrated C D} (E : D.Axis)

@[simp] theorem coords_read (p : E.E × ℝ) : E.coords (E.read p) = p := by
  simp [coords,read]

theorem continuous_coords : Continuous E.coords :=
  E.e.symm.continuous.comp (continuous_id.sub continuous_const)

def horizontal (q : ℕ × D.Y) := (q.1,(E.coords q.2).1)
def height (q : ℕ × D.Y) := (E.coords q.2).2

theorem horizontal_limit : Tendsto E.horizontal (atTop ×ˢ 𝓝 D.b) (atTop ×ˢ 𝓝 E.b) :=
  tendsto_fst.prodMk ((E.continuous_coords.fst.tendsto _).comp tendsto_snd)

theorem height_limit : Tendsto E.height (atTop ×ˢ 𝓝 D.b) (𝓝 E.t) :=
  (E.continuous_coords.snd.tendsto _).comp tendsto_snd

/-- Positive unit bounds from a visible centre. -/
structure SectionWidth (C : A.Contacts F m) (E : D.Axis) where
  param : ℕ × E.E → B.X × A.E
  width : ℕ × E.E → ℝ
  lower : ℝ
  upper : ℝ
  positive : 0 < lower
  large : Tendsto param (atTop ×ˢ 𝓝 E.b) A.rest.ranges
  small : Tendsto width (atTop ×ˢ 𝓝 E.b) (𝓝 0)
  mass : ∀ᶠ q in atTop ×ˢ 𝓝 E.b, lower ≤ C.H (param q) / width q ^ (2*m.factorial) ∧
    C.H (param q) / width q ^ (2*m.factorial) ≤ upper

namespace SectionWidth
variable {E} (T : SectionWidth C E)

theorem unit : ∀ᶠ q in atTop ×ˢ 𝓝 E.b, T.width q ≠ 0 := by
  filter_upwards [T.mass] with q hq he
  rw [he,zero_pow (by positivity),div_zero] at hq
  exact T.positive.not_ge hq.1

def size (q : ℕ × D.Y) := T.width (E.horizontal q)
def numerator (q : ℕ × D.Y) :=
  A.field F (C.chart.restore (T.param (E.horizontal q),T.size q * E.height q))

theorem bounded : ∃ M, ∀ᶠ q in atTop ×ˢ 𝓝 D.b, |T.numerator q / T.size q^m| ≤ M :=
  C.divided_bound (T.large.comp E.horizontal_limit) (T.small.comp E.horizontal_limit)
    (E.horizontal_limit.eventually T.unit) E.height_limit
    (E.horizontal_limit.eventually (T.mass.mono fun _ h => h.2))

/-- Two value errors for the *same* fixed field at all trial
locations. The weights are measured before calibration. -/
structure Accurate (R : Calibrated C D) : Prop where
  relative : ∀ᶠ y in 𝓝 D.b, Tendsto (fun q => R.width (D.slice q) / T.size q)
    (atTop ×ˢ 𝓝 y) (𝓝 1)
  error : ∀ᶠ y in 𝓝 D.b, Tendsto (fun q =>
    (F (R.project (D.slice q)) - T.numerator q) / T.size q^m) (atTop ×ˢ 𝓝 y) (𝓝 0)

variable {T}

theorem Accurate.bounded (h : T.Accurate R) : D.BoundedValues R.field := by
  obtain ⟨M,he⟩ := T.bounded
  obtain ⟨N,hn⟩ := perturbed_bound h.relative.self_of_nhds h.error.self_of_nhds he
  exact bounded_slice hn

def Accurate.reference (h : T.Accurate R) : R.Reference E := by
  have hh : Tendsto (fun i => (i,E.y i)) atTop (atTop ×ˢ 𝓝 E.b) := tendsto_id.prodMk E.rest.hy
  have hc : Continuous E.read := continuous_const.add E.e.continuous
  have hv : Tendsto (fun v => E.read (E.b,v)) (𝓝 E.t) (𝓝 D.b) := by
    rw [← E.read_coords D.b]
    exact (hc.tendsto _).comp (tendsto_const_nhds.prodMk_nhds tendsto_id)
  have ht (v : ℝ) : Tendsto (fun i => (i,E.read (E.y i,v))) atTop (atTop ×ˢ 𝓝 (E.read (E.b,v))) :=
    tendsto_id.prodMk ((hc.tendsto _).comp (E.rest.hy.prodMk_nhds tendsto_const_nhds))
  refine ⟨_,_,_,_,T.positive,T.large.comp hh,T.small.comp hh,hh.eventually T.mass,?_,?_⟩
  · filter_upwards [hv.eventually h.relative] with v hu
    simpa only [comp_def,size,horizontal,coords_read,slice,Calibrated.trial,put,rest,atHit] using
      hu.comp (ht v)
  filter_upwards [hv.eventually h.error] with v hu
  simpa only [comp_def,numerator,size,horizontal,height,coords_read,slice,Calibrated.trial,put,rest,atHit] using
    hu.comp (ht v)

end SectionWidth
end Axis
end Hilbert16.Elimination.Box
