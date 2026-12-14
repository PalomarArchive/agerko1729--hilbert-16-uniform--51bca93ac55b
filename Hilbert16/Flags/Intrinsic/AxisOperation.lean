module

public import Hilbert16.Flags.Intrinsic.AxisRing
public import Hilbert16.Flags.Intrinsic.MirrorRegister

@[expose] public section

/-! Compact operations and the symmetric mean preserve
holomorphy on the real axis. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph.Folio
open Flags Layout Elimination Transfer Complexify
variable {α ι : Type} [Fintype ι] {B : Box} {D : System α} {G : StateGraph D B}
  {P : G.Folio ι} {s : Filter (Point D.n (ι→ℂ))}
  {U : Tree D.n (ι→ℂ) (D.n+1)} {f : B.Scalar}

theorem AxisTests.operates (h : P.AxisTests s) : (P.axisRing s).Operates := by
  classical
  intro I _ F b g hf ht hg
  choose U hu hd he hv hl hi using fun i => h.bounded (hf i) (tendsto_pi_nhds.mp (ht.mono_left B.ranges_le_nearby) i)
  obtain ⟨V,hV,hv'⟩ := Complexify.exists_local hg
  refine ⟨Tree.operation U hd V,⟨Fits.operation (fun i => (hu i).1) hd hv hi hV,?_⟩,?_⟩
  · rw [Tree.operation_root]
    have hb : Tendsto (fun x i => (U i).root x) s (𝓝 (Complexify.lift b)) := tendsto_pi_nhds.mpr hl
    filter_upwards [eventually_all.mpr fun i => (hu i).2,hb.eventually hV.eventually_analyticAt] with x hx hy
    exact hy.comp_of_eq (AnalyticAt.pi hx) rfl
  rw [Tree.operation_root]
  filter_upwards [eventually_all.mpr he,ht.eventually hv'] with w hw hh
  exact (congrArg V (funext hw)).trans hh

lemma OnAxis.reflectMix (hu : P.OnAxis s U) (hm : P.Mirrored) (hs : Tendsto star s s) (a b : ℂ) :
    P.OnAxis s (U.reflectMix a b) := by
  refine ⟨hu.1.reflectMix hm a b,?_⟩
  rw [Tree.reflectMix_root]
  filter_upwards [hu.2,hs.eventually hu.2] with x hx hy
  exact (analyticAt_const.mul hx).add (analyticAt_const.mul (Complexify.analytic_star hy))

theorem AxisTests.pilot (h : P.AxisTests s) (hm : P.Mirrored) (hs : Tendsto star s s)
    (hf : f ∈ (P.axisRing s).ring) {c : ℝ} (ht : Tendsto f B.ranges (𝓝 c)) :
    ∃ U : Tree D.n (ι→ℂ) (D.n+1),P.OnAxis s U ∧ U.Clean ∧ RealLayers U P.y ∧
      (U.root ∘ P.view =ᶠ[B.nearby] Complex.ofReal ∘ f) ∧ U.centerValue P.center = c ∧
      Tendsto U.root s (𝓝 (c:ℂ)) ∧ ∀ S ∈ 𝓝 (c:ℂ),∀ᶠ t in P.m,(P.regs t).Inside S U := by
  obtain ⟨V,hv,hd,he,_,_,_⟩ := h.bounded hf ht
  have hu : P.OnAxis s V.pilot := hv.reflectMix hm hs _ _
  have hr := hm.read he
  obtain ⟨O,ho⟩ := h.real hu hr
  have he := ho.value ht
  have hh := h.controls hu ho.radial.near (ho.trim (Box.bounded_of_limit ht))
  rw [he] at hh
  exact ⟨V.pilot,hu,hd.reflectMix _ _,V.pilot_layers _,hr,he,hh.1,
    fun S hs => (hh.2 S hs).mono fun _ ht => ht.2.2⟩

end Hilbert16.Insertion.StateGraph.Folio
