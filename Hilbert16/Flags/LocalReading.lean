module

public import Hilbert16.Flags.RestrictTree

@[expose] public section

/-! A transfer recipe defined near the ordinary center of a real flag. -/

noncomputable section
open Function Filter Set Metric Topology
namespace Hilbert16.Elimination.Flagged
open Flags Layout Transfer
variable {ι : Type} [Fintype ι] {x : ℕ → ι → ℝ} (C : Flagged x)
  (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]

structure SliceMap where
  lift : C.box.Y → Y
  analytic : ∀ᶠ y in 𝓝 C.box.b, AnalyticAt ℝ lift y
  bg : Fin (C.n+1) → Y → ℂ
  background : ∀ᶠ y in 𝓝 C.box.b, ∀ k i, C.layout.dep i → bg i (lift y) = C.bg i (k,y)

namespace SliceMap
variable {C Y} (S : C.SliceMap Y)

def Fits (J : Set C.box.Y) (D : Tree C.n Y (C.n+1)) : Prop :=
  C.layout.Certified S.bg (S.lift '' J) D le_rfl ∧
    ∀ᶠ A in atTop, C.layout.HoloAll A S.bg (S.lift '' J) D.root

structure Represents (D : Tree C.n Y (C.n+1)) (g : C.box.Scalar) : Prop where
  fits : ∃ J ∈ 𝓝 C.box.b, S.Fits J D
  value : ∀ᶠ w in C.box.nearby, D.root (C.pointAt S.lift w) = g w

variable {S} {D E : Tree C.n Y (C.n+1)} {J K : Set C.box.Y} {g f : C.box.Scalar}

omit [IsScalarTower ℝ ℂ Y] in
lemma Fits.restrict (h : S.Fits J D) (hk : K ⊆ J) : S.Fits K D :=
  ⟨h.1.restrict (image_mono hk),h.2.mono fun _ hh => hh.restrict (image_mono hk)⟩

omit [IsScalarTower ℝ ℂ Y] in
theorem Represents.reading (h : S.Represents D g) :
    ∃ J, C.Reading S.lift S.bg J D g := by
  obtain ⟨K,hK,hf⟩ := h.fits
  have hv := Box.ordinary_near (h.value.filter_mono C.box.ranges_le_nearby)
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp
    ((show ∀ᶠ y in 𝓝 C.box.b, y ∈ K from hK).and
      (S.analytic.and (S.background.and hv)))
  let J := ball C.box.b r
  have ht := hf.restrict (show J ⊆ K from fun _ hy => (he hy).1)
  refine ⟨J,isOpen_ball,(convex_ball _ _).isPreconnected,mem_ball_self hr,
    fun y hy => (he hy).2.1,fun w hw => (he hw).2.2.1 w.1,?_,ht.1,ht.2⟩
  intro y hy
  have hv := (he hy).2.2.2
  rw [C.input_filter] at hv
  exact hv

def Represents.series (h : S.Represents D g) := h.reading.choose_spec.series

theorem Represents.series_formal (h : S.Represents D g) (hl : D.Legal (S.lift '' J))
    (ha : AnalyticOnNhd ℝ S.lift J) (hb : C.box.b ∈ J) :
    h.series = D.formal (Read.slice ha hb) := by
  let R := h.reading.choose_spec
  refine Series.ext fun e => ?_
  change (D.formal (Read.slice R.analytic R.mem)).coeff e = _
  rw [Tree.formal_coeff _ R.tree.legal,Tree.formal_coeff _ hl]
  rfl

theorem Represents.zero_iff (h : S.Represents D g) : h.series = 0 ↔ g =ᶠ[C.box.nearby] 0 :=
  h.reading.choose_spec.local_identity_iff h.value

theorem Represents.first (h : S.Represents D g) (hn : h.series ≠ 0) :
    ∃ P : C.weights.First g, IsLeast {e | h.series.coeff e ≠ 0} P.order ∧
      h.series.coeff P.order = AnalyticGerm.of (fun y => (P.coeff y : ℂ))
        ((Complex.ofRealCLM.analyticAt _).comp P.analytic) :=
  h.reading.choose_spec.series_first hn

omit [IsScalarTower ℝ ℂ Y] in
theorem Represents.congr (h : S.Represents D g) (he : g =ᶠ[C.box.nearby] f) : S.Represents D f :=
  ⟨h.fits,(h.value.and he).mono fun _ hv => hv.1.trans (congrArg Complex.ofReal hv.2)⟩

omit [IsScalarTower ℝ ℂ Y] in
lemma Represents.common (h : S.Represents D g) (h' : S.Represents E f) :
    ∃ J ∈ 𝓝 C.box.b, AnalyticOnNhd ℝ S.lift J ∧ S.Fits J D ∧ S.Fits J E := by
  obtain ⟨U,hu,hd⟩ := h.fits
  obtain ⟨V,hv,he⟩ := h'.fits
  refine ⟨{y | AnalyticAt ℝ S.lift y} ∩ (U ∩ V),
    inter_mem S.analytic (inter_mem hu hv),fun _ hy => hy.1,
    hd.restrict (fun _ hy => hy.2.1),he.restrict (fun _ hy => hy.2.2)⟩

omit [IsScalarTower ℝ ℂ Y] in
theorem Represents.add (h : S.Represents D g) (h' : S.Represents E f) : S.Represents (D.plus E) (g+f) := by
  obtain ⟨J,hj,_,hd,he⟩ := h.common h'
  refine ⟨⟨J,hj,hd.1.plus he.1,?_⟩,?_⟩
  · rw [Tree.plus_root]
    filter_upwards [hd.2,he.2] with A hd he using hd.add he
  filter_upwards [h.value,h'.value] with w hd he
  simp [hd,he]

omit [IsScalarTower ℝ ℂ Y] in
theorem Represents.mul (h : S.Represents D g) (h' : S.Represents E f) : S.Represents (D.product E) (g*f) := by
  obtain ⟨J,hj,_,hd,he⟩ := h.common h'
  refine ⟨⟨J,hj,hd.1.product he.1,?_⟩,?_⟩
  · rw [Tree.product_root]
    filter_upwards [hd.2,he.2] with A hd he using hd.mul he
  filter_upwards [h.value,h'.value] with w hd he
  simp [hd,he]

theorem Represents.series_add (h : S.Represents D g) (h' : S.Represents E f) :
    (h.add h').series = h.series + h'.series := by
  obtain ⟨J,hj,ha,hd,he⟩ := h.common h'
  have hb := mem_of_mem_nhds hj
  rw [(h.add h').series_formal (hd.1.plus he.1).legal ha hb,h.series_formal hd.1.legal ha hb,
    h'.series_formal he.1.legal ha hb,Tree.formal_plus _ hd.1.legal he.1.legal]

theorem Represents.series_mul (h : S.Represents D g) (h' : S.Represents E f) :
    (h.mul h').series = h.series * h'.series := by
  obtain ⟨J,hj,ha,hd,he⟩ := h.common h'
  have hb := mem_of_mem_nhds hj
  rw [(h.mul h').series_formal (hd.1.product he.1).legal ha hb,h.series_formal hd.1.legal ha hb,
    h'.series_formal he.1.legal ha hb,Tree.formal_product _ hd.1.legal he.1.legal]

end SliceMap
end Hilbert16.Elimination.Flagged
