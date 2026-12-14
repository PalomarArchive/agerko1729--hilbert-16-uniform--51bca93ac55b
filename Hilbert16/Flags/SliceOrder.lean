module

public import Hilbert16.Flags.SliceArray

@[expose] public section

/-! The least exponent and its analytic germ determine the real normalization. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination
open Flags Layout Transfer

theorem Scales.First.not_zero {B : Box} {n : ℕ} {D : Scales B n} {g : B.Scalar}
    (P : D.First g) : ¬ g =ᶠ[B.ranges] 0 := by
  intro hz
  apply P.nonzero
  have : B.free.NeBot := B.hx.neBot
  filter_upwards [P.limit,Box.ordinary_near hz] with y ht hz
  have he : Tendsto (D.normalize P.order g) (B.free ×ˢ 𝓝 y) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hz] with w hw
    simp [Scales.normalize,hw]
  exact tendsto_nhds_unique ht he

namespace Flagged
variable {ι : Type} [Fintype ι] {x : ℕ → ι → ℝ} {C : Flagged x}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
  {ξ : C.box.Y → Y} {bg : Fin (C.n+1) → Y → ℂ} {J : Set C.box.Y}
  {D : Tree C.n Y (C.n+1)} {g : C.box.Scalar} (h : C.Reading ξ bg J D g)

def Reading.series : Series (C.n+1) (AnalyticGerm ℝ ℂ C.box.b) :=
  D.formal (Read.slice h.analytic h.mem)

theorem Reading.series_zero : h.series = 0 ↔ D.Null (ξ '' J) :=
  Tree.formal_slice_zero h.tree.legal h.analytic h.isOpen h.conn h.mem h.diagonal

theorem Reading.series_zero_iff : h.series = 0 ↔ g =ᶠ[C.box.ranges] 0 := by
  rw [h.series_zero]
  refine ⟨fun hn => h.identical hn h.mem,fun hz => ?_⟩
  by_contra hn
  exact (h.first_of_nonnull hn).some.not_zero hz

theorem Reading.local_identity_iff (hv : ∀ᶠ w in C.box.nearby, D.root (C.pointAt ξ w) = g w) :
    h.series = 0 ↔ g =ᶠ[C.box.nearby] 0 := by
  refine ⟨fun hh => ?_,fun he => h.series_zero_iff.mpr (he.filter_mono C.box.ranges_le_nearby)⟩
  filter_upwards [h.null_near (h.series_zero.mp hh) h.mem,hv] with w hw he
  exact Complex.ofReal_eq_zero.mp (he.symm.trans hw)

theorem Reading.series_first (hn : h.series ≠ 0) :
    ∃ P : C.weights.First g, IsLeast {e | h.series.coeff e ≠ 0} P.order ∧
      h.series.coeff P.order = AnalyticGerm.of (fun y => (P.coeff y : ℂ))
        ((Complex.ofRealCLM.analyticAt _).comp P.analytic) := by
  obtain ⟨v,f,d,hf,ha,y,hy,hne⟩ := h.tree.legal.first (mt h.series_zero.mpr hn) h.diagonal
  let a := fun y => (f (ξ y)).re
  have hh : AnalyticOnNhd ℝ a J := fun y hy =>
    (Complex.reCLM.analyticAt _).comp (Read.analytic_slice h.analytic ha y hy)
  have ht y (hy : y ∈ J) := h.normalized hf hy (ha _ (mem_image_of_mem _ hy)).continuousAt
  have hb : ¬ a =ᶠ[𝓝 C.box.b] 0 := by
    intro hz
    obtain ⟨z,hz',rfl⟩ := hy
    have he := hh.eqOn_zero_of_preconnected_of_eventuallyEq_zero h.conn h.mem hz hz'
    exact hne (Complex.ext he (ht _ hz').1)
  let P : C.weights.First g := ⟨v,a,hh _ h.mem,hb,(h.isOpen.eventually_mem h.mem).mono fun _ hy => (ht _ hy).2⟩
  have he : h.series.coeff v = (Read.slice h.analytic h.mem).map f := by
    rw [Reading.series,Tree.formal_coeff _ h.tree.legal,hf.at_order]
  refine ⟨P,⟨?_,?_⟩,?_⟩
  · intro hz
    have hz' := (Read.slice_eq_zero h.analytic h.isOpen h.conn h.mem ha).mp (he.symm.trans hz)
    exact hne (hz' hy)
  · intro t hne
    by_contra! hl
    apply hne
    rw [Reading.series,Tree.formal_coeff _ h.tree.legal]
    exact (Read.slice_eq_zero h.analytic h.isOpen h.conn h.mem (h.tree.legal.analytic_array _)).mpr (hf.before t hl)
  refine he.trans ?_
  rw [Read.slice_eq h.analytic h.mem ha]
  refine (AnalyticGerm.of_eq (Read.analytic_slice h.analytic ha _ h.mem)
    ((Complex.ofRealCLM.analyticAt _).comp P.analytic)).mpr ?_
  filter_upwards [h.isOpen.eventually_mem h.mem] with z hz
  exact Complex.ext rfl (ht _ hz).1

end Flagged
end Hilbert16.Elimination
