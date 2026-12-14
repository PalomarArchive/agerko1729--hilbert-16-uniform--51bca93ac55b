module

public import Hilbert16.Flags.SeamTests

@[expose] public section

/-! A cleared tree recovers the central value even when
the leading analytic germ vanishes at the selected centre. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Transfer.Tree
open Flags
variable {n q d : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J : Set Y}
  {U : Tree n Y q} {v : Exponent q} {g : Y → ℂ}

lemma First.pair_lead (h : First J U v g d) (hu : U.Legal J) :
    ∃ G,Lead J U v G d ∧ G true = g ∧ ∀ σ,AnalyticOnNhd ℂ (G σ) J := by
  induction h with
  | pair F _ => exact ⟨F,.pair _,rfl,hu⟩
  | step h _ ih =>
    obtain ⟨G,hG,he,ha⟩ := ih (hu.2 _)
    exact ⟨G,.step h hG,he,ha⟩

end Hilbert16.Transfer.Tree

namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α : Type} {B : Box} {D : System α} {G : StateGraph D B}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {f : B.Scalar}
  {U : Tree D.n Y (D.n+1)} {O : Set (ComplexSpace B.Y)} {ρ : ComplexSpace B.Y → Y}

theorem SeamTests.central (h : G.SeamTests U ρ O f) (hc : U.Cleared (ρ '' O) 0) :
    Tendsto (Complex.ofReal ∘ f) B.nearby (𝓝 (U.centerValue (ρ (incline B.Y B.b)))) := by
  obtain ⟨d,_,hd⟩ := hc.first_cost
  obtain ⟨g,hg,he,ha⟩ := hd.pair_lead h.radial.legal
  obtain ⟨a,_,hr,⟨S⟩⟩ := h.real d 0
  rw [Scales.normalize_zero] at hr
  have ht := S.precise h.radial hg ha
  let b := incline B.Y B.b
  have hb := mem_of_mem_nhds h.radial.near
  let F := g true ∘ ρ ∘ incline B.Y ∘ Prod.snd (α:=B.X)
  have hl : Tendsto F B.blurred (𝓝 (g true (ρ b))) :=
    (ha true _ (mem_image_of_mem _ hb)).continuousAt.tendsto.comp
      ((h.radial.analytic _ hb).continuousAt.tendsto.comp ((incline B.Y).continuous.continuousAt.tendsto.comp tendsto_snd))
  have hu : Tendsto (a-F) B.blurred (𝓝 0) :=
    squeeze_zero_norm' ht (tendsto_inv_atTop_zero.comp (G.terminal_blur B.b))
  have hv := hu.add hl
  simp only [Pi.sub_apply,sub_add_cancel,zero_add,he] at hv
  exact (hv.mono_left B.nearby_le_blurred).congr' hr

theorem SeamTests.value (h : G.SeamTests U ρ O f) {c : ℝ} (ht : Tendsto f B.ranges (𝓝 c)) :
    U.centerValue (ρ (incline B.Y B.b)) = c := by
  have : B.ranges.NeBot := B.hits.neBot
  exact tendsto_nhds_unique ((h.central (h.trim (Box.bounded_of_limit ht))).mono_left B.ranges_le_nearby)
    (Complex.continuous_ofReal.continuousAt.tendsto.comp ht)

end Hilbert16.Insertion.StateGraph
