module

public import Hilbert16.Flags.ReadSeam

@[expose] public section

/-! Quantitative leading order on an implicit graph obtained
from holomorphic radial tests and receding real hits. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α : Type} {B : Box} {D : System α} (G : StateGraph D B)
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {f : B.Scalar}
  {D' : Tree D.n Y (D.n+1)} {g : Bool → Y → ℂ} {v : Exponent (D.n+1)} {d : ℕ}
  {O : Set (ComplexSpace B.Y)} {ρ : ComplexSpace B.Y → Y}

local notation "Z" => B.X × B.Y
local notation "J" => ρ '' O
local notation "b" => incline B.Y B.b
local notation "ζ" => G.W.Z (Fin.last D.n)

structure SeamTests (D' : Tree D.n Y (D.n+1)) (ρ : ComplexSpace B.Y → Y) (O : Set (ComplexSpace B.Y))
    (f : B.Scalar) : Prop where
  radial : RadialTests ρ O D'
  real : ∀ d v,∃ a : B.X × B.Y → ℂ,(∀ᶠ x in B.blurred,AnalyticAt ℝ a x) ∧
    (a =ᶠ[B.nearby] Complex.ofReal ∘ G.W.normalize v f) ∧ Nonempty (G.ReadSeam D' ρ O d v a)

variable {G}

theorem real_of_precise {a : B.X × B.Y → ℂ} {t : B.Y → ℂ}
    (he : ∀ᶠ x in B.nearby,(a x).im = 0)
    (ht : ∀ᶠ x in B.blurred,‖a x - t x.2‖ ≤ (ζ x)⁻¹) :
    ∀ᶠ y in 𝓝 B.b,(t y).im = 0 := by
  filter_upwards [Box.ordinary_near (he.filter_mono B.ranges_le_nearby),B.blur_near ht] with y he ht
  have hs := B.hx.prodMk (tendsto_const_nhds (x:=y))
  have hv := hs.mono_right (prod_mono B.free_le_blur le_rfl)
  have hu : ∀ᶠ i in atTop, ‖a (B.x i,y)-t y‖ ≤ (ζ (B.x i,y))⁻¹ := hv.eventually ht
  have hh := squeeze_zero_norm' hu (tendsto_inv_atTop_zero.comp ((G.terminal_blur y).comp hv))
  have hr : Tendsto (fun i => a (B.x i,y)) atTop (𝓝 (t y)) := by
    simpa only [sub_add_cancel,zero_add] using hh.add_const (t y)
  exact tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hr)
    (tendsto_const_nhds.congr' ((hs.eventually he).mono fun _ h => h.symm))

variable (h : G.SeamTests D' ρ O f)
include h

theorem SeamTests.null (hz : D'.Null J) : f =ᶠ[B.nearby] 0 := by
  obtain ⟨a,_,he,⟨S⟩⟩ := h.real 0 0
  rw [Scales.normalize_zero] at he
  filter_upwards [he,(S.null hz).filter_mono B.nearby_le_blurred] with x he hz
  exact Complex.ofReal_eq_zero.mp (he.symm.trans hz)

theorem SeamTests.leading (hv : Tree.Lead J D' v g d)
    (hg : ∀ σ,AnalyticOnNhd ℂ (g σ) J) (hne : ∃ x ∈ J,∃ σ,g σ x ≠ 0) :
    ∃ s : G.Seam f,s.index = v ∧ s.leading = (fun x => (g true (ρ (incline B.Y x))).re) := by
  obtain ⟨a,ha,he,⟨s⟩⟩ := h.real d v
  let F := g true ∘ ρ
  let t := F ∘ incline B.Y
  have hb := mem_of_mem_nhds h.radial.near
  have hf : AnalyticOnNhd ℂ F O := fun x hx =>
    (hg true _ (mem_image_of_mem _ hx)).comp (h.radial.analytic _ hx)
  have hu : AnalyticAt ℝ t B.b := ((hf _ hb).restrictScalars (𝕜:=ℝ)).comp ((incline B.Y).analyticAt _)
  have herr := s.precise h.radial hv hg
  have hi : ∀ᶠ y in 𝓝 B.b,(t y).im = 0 :=
    real_of_precise (he.mono fun _ he => congrArg Complex.im he) herr
  have hn : ¬ Complex.re ∘ t =ᶠ[𝓝 B.b] 0 := by
    intro hz
    have ht : t =ᶠ[𝓝 B.b] 0 := (hz.and hi).mono fun _ h => Complex.ext h.1 h.2
    have hf' := hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero h.radial.connected hb
      (uniqueness (hf _ hb) ht)
    obtain ⟨_,⟨x,hx,rfl⟩,σ,hσ⟩ := hne
    apply hσ
    cases σ
    · exact (h.radial.agreement hv hg (mem_image_of_mem _ hx)).trans (hf' hx)
    exact hf' hx
  refine ⟨⟨v,Complex.re ∘ t,(Complex.reCLM.analyticAt _).comp hu,hn,Complex.re ∘ a,
    he.mono fun _ he => congrArg Complex.re he,ha.mono fun _ ha => (Complex.reCLM.analyticAt _).comp ha,?_⟩,rfl,rfl⟩
  filter_upwards [herr] with x hx
  exact (Complex.abs_re_le_norm (a x - t x.2)).trans hx

theorem SeamTests.report : f =ᶠ[B.nearby] 0 ∨ Nonempty (G.Seam f) := by
  by_cases hz : D'.Null J
  · exact .inl (h.null hz)
  obtain ⟨v,g,d,hv,hg,hne⟩ := h.radial.legal.lead hz
  exact .inr ⟨(h.leading hv hg hne).choose⟩

theorem SeamTests.trim (hb : B.BoundedValues f) : D'.Cleared J 0 := by
  by_cases hz : D'.Null J
  · exact hz.cleared 0
  obtain ⟨v,g,d,hv,hg,hne⟩ := h.radial.legal.lead hz
  obtain ⟨s,hs,_⟩ := h.leading hv hg hne
  have hn : 0 ≤ v := hs ▸ s.first.nonneg hb
  exact (hv.diagonal (h.radial.agreement hv hg)).cleared.lower hn

end Hilbert16.Insertion.StateGraph
