module

public import Hilbert16.Flags.Intrinsic.Blur
public import Hilbert16.Flags.JetOperation

@[expose] public section

/-! Real leading terms on a blurred chart. One uniform remainder
estimate at the moving ordinary centre also controls every fixed
ordinary target in a neighborhood. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Elimination
variable {α : Type} {B : Box} {D : System α} (G : StateGraph D B)

structure Seam (f : B.Scalar) where
  index : Exponent (D.n+1)
  leading : B.Y → ℝ
  regular : AnalyticAt ℝ leading B.b
  nonzero : ¬ leading =ᶠ[𝓝 B.b] 0
  value : B.Scalar
  reads : value =ᶠ[B.nearby] G.W.normalize index f
  analytic : ∀ᶠ x in B.blurred, AnalyticAt ℝ value x
  error : ∀ᶠ x in B.blurred,|value x - leading x.2| ≤ (G.W.Z (Fin.last D.n) x)⁻¹

def Reports (R : B.GermRing) := ∀ {f}, f ∈ R.full → f =ᶠ[B.nearby] 0 ∨ Nonempty (G.Seam f)

variable {G} {R : B.GermRing} {f : B.Scalar}

lemma Seam.limit (S : G.Seam f) :
    ∀ᶠ y in 𝓝 B.b,Tendsto S.value (B.blur ×ˢ 𝓝 y) (𝓝 (S.leading y)) := by
  filter_upwards [B.blur_near S.error,S.regular.eventually_analyticAt] with y he ha
  have ht : Tendsto (S.value - S.leading ∘ Prod.snd) (B.blur ×ˢ 𝓝 y) (𝓝 0) :=
    squeeze_zero_norm' he (tendsto_inv_atTop_zero.comp (G.terminal_blur y))
  have hh := ht.add (ha.continuousAt.tendsto.comp (show Tendsto Prod.snd (B.blur ×ˢ 𝓝 y) _ from tendsto_snd))
  simpa only [Pi.sub_apply,comp_apply,sub_add_cancel,zero_add] using hh

def Seam.first (S : G.Seam f) : G.W.First f where
  order := S.index
  coeff := S.leading
  analytic := S.regular
  nonzero := S.nonzero
  limit := by
    filter_upwards [S.limit,Box.ordinary_near (S.reads.filter_mono B.ranges_le_nearby)] with y ht he
    exact (ht.mono_left (prod_mono B.free_le_blur le_rfl)).congr' he

lemma Reports.order (h : G.Reports R) (hf : f ∈ R.full) : f =ᶠ[B.nearby] 0 ∨ Nonempty (G.W.First f) :=
  (h hf).imp_right fun ⟨S⟩ => ⟨S.first⟩

lemma Reports.asymptotic (h : G.Reports R) (hf : f ∈ R.full) : G.W.Asymptotic f := by
  rcases h.order hf with hz|he
  · left
    filter_upwards [Box.ordinary_near (hz.filter_mono B.ranges_le_nearby)] with y hy
    exact tendsto_const_nhds.congr' (hy.mono fun _ hx => hx.symm)
  exact Or.inr he

structure TraceOnBlur {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : B.X × B.Y → Y) where
  value : B.X × B.Y → Y
  reads : value =ᶠ[B.nearby] f
  analytic : ∀ᶠ x in B.blurred, AnalyticAt ℝ value x
  limit : ∀ᶠ y in 𝓝 B.b, ∃ c,Tendsto value (B.blur ×ˢ 𝓝 y) (𝓝 c)

theorem Reports.trace (h : G.Reports R) (hf : f ∈ R.full) {c : ℝ} (ht : Tendsto f B.ranges (𝓝 c)) :
    Nonempty (TraceOnBlur (B:=B) f) := by
  let u := fun x => f x + (1-c)
  have hu : u ∈ R.full := R.full.add_mem hf (fun k => Box.GermRing.Layer.constants R k _)
  have he : Tendsto u B.ranges (𝓝 1) := by simpa only [add_sub_cancel] using ht.add_const (1-c)
  have : B.ranges.NeBot := B.hits.neBot
  have hn : ¬ Tendsto u B.ranges (𝓝 0) := fun hz => one_ne_zero (tendsto_nhds_unique he hz)
  rcases h hu with hz|⟨⟨S⟩⟩
  · exact (hn (tendsto_const_nhds.congr' (hz.filter_mono B.ranges_le_nearby).symm)).elim
  have hi : S.index = 0 := le_antisymm
    (le_of_not_gt fun hp => hn (S.first.small hp).self_of_nhds) (S.first.nonneg (Box.bounded_of_limit he))
  have hr := S.reads
  rw [hi,Scales.normalize_zero] at hr
  exact ⟨⟨fun x => S.value x - (1-c),hr.mono fun _ he => (congrArg (· - (1-c)) he).trans (add_sub_cancel_right _ _),
    S.analytic.mono fun _ he => he.sub analyticAt_const,S.limit.mono fun _ ht => ⟨_,ht.sub_const _⟩⟩⟩

end Hilbert16.Insertion.StateGraph
