module

public import Hilbert16.Flags.Intrinsic.FolioTests

@[expose] public section

/-! Holomorphic operations on finite tuples and their
real restrictions preserve a tested register algebra. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph.Folio
open Flags Layout Elimination Transfer Complexify
variable {α ι I : Type} [Fintype ι] [Fintype I] {B : Box} {D : System α} {G : StateGraph D B}
  {P : G.Folio ι} {q : ℕ} {U : I → Tree D.n (ι→ℂ) q}
  {g : (I→ℂ) → ℂ} {c : I→ℂ}

theorem Fits.operation [DecidableEq I] (hu : ∀ i,P.Fits (U i)) (hc : ∀ i,(U i).Clean)
    (he : ∀ i,(U i).centerValue P.center = c i)
    (hi : ∀ i,∀ S ∈ 𝓝 (c i),∀ᶠ t in P.m,(P.regs t).Inside S (U i))
    (hg : AnalyticAt ℂ g c) : P.Fits (Tree.operation U hc g) := by
  obtain ⟨r,hr,hg⟩ := Metric.mem_nhds_iff.mp hg.eventually_analyticAt
  let s := fun i => Metric.ball (c i) r
  let S := Set.pi univ s
  have hs : S = Metric.ball c r := by
    ext x
    simp [S,s,dist_pi_lt_iff hr]
  have ha : AnalyticOnNhd ℂ g S := fun _ hx => hg (hs ▸ hx)
  obtain ⟨O,ho,hl⟩ := Fits.common hu
  have ht := Tree.analytic_tipFeed U hl _ (mem_image_of_mem _ (mem_of_mem_nhds ho))
  have h₀ : Tree.tipFeed U P.center = c := by rw [Tree.center_feed];exact funext he
  let W := O ∩ (Tree.tipFeed U ∘ P.ρ) ⁻¹' S
  have hw : W ∈ 𝓝 (incline B.Y B.b) := by
    refine inter_mem ho ((ht.comp P.analytic).continuousAt.tendsto ?_)
    change S ∈ 𝓝 (Tree.tipFeed U P.center)
    rw [h₀,hs];exact Metric.ball_mem_nhds _ hr
  have hL (i) : (U i).Legal (P.ρ '' W) := (hl i).restrict (image_mono inter_subset_left)
  have hT : MapsTo (Tree.tipFeed U) (P.ρ '' W) S := by rintro _ ⟨z,hz,rfl⟩;exact hz.2
  refine ⟨⟨W,hw,Tree.legal_operation U hc g hL hT ha⟩,?_⟩
  filter_upwards [eventually_all.mpr (fun i => (hu i).eventually (hL i)),
    eventually_all.mpr (fun i => hi i (s i) (Metric.ball_mem_nhds _ hr))] with t ht hi
  exact ((Register.Inside.tuple hi).operation ht hc hT ha).checked

theorem Tests.operates (h : P.Tests) (hc : P.Controls) : P.algebra.Operates := by
  classical
  intro I _ F b s hf ht hs
  choose U hu hd he hv hi using fun i => h.bounded hc (hf i) (tendsto_pi_nhds.mp (ht.mono_left B.ranges_le_nearby) i)
  obtain ⟨V,hV,hv'⟩ := Complexify.exists_local hs
  refine ⟨Tree.operation U hd V,Fits.operation hu hd hv hi hV,?_⟩
  rw [Tree.operation_root]
  filter_upwards [eventually_all.mpr he,ht.eventually hv'] with w hw hh
  exact (congrArg V (funext hw)).trans hh

end Hilbert16.Insertion.StateGraph.Folio
