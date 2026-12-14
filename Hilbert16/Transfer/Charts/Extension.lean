module

public import Hilbert16.Transfer.Charts.Identity

@[expose] public section

/-! Simultaneous complexification on a neighbourhood of
the full real analytic locus, using agreement on overlaps. -/

noncomputable section
namespace Hilbert16.Transfer
open Flags Filter Set Topology
variable {X X' Y Y' : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup X'] [NormedSpace ℝ X']
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y]
  [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [NormedSpace ℂ Y'] [IsScalarTower ℝ ℂ Y']

namespace RealForm
variable (D : RealForm X Y)
open Metric

theorem unique {f g : Y → ℂ} {x : X} (hf : AnalyticAt ℂ f (D.toC x)) (hg : AnalyticAt ℂ g (D.toC x))
    (he : ∀ᶠ u in 𝓝 x, f (D.toC u)=g (D.toC u)) : f =ᶠ[𝓝 (D.toC x)] g := by
  have ht := D.re.continuous.tendsto (D.toC x)
  rw [D.left] at ht
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp (hf.eventually_analyticAt.and (hg.eventually_analyticAt.and (ht.eventually he)))
  let U := ball (D.toC x) r
  have hc : EqOn f g (D.tube U) := D.identity isOpen_ball (convex_ball _ _)
    (fun _ h' => (h h').1) (fun _ h' => (h h').2.1) (fun _ h' => by simpa [D.left] using (h h').2.2)
  exact ((D.open_tube isOpen_ball).eventually_mem (D.toC_mem.mpr (mem_ball_self hr))).mono fun _ hu => hc hu

structure Chart (F : X → ℝ) where
  U : Set Y
  G : Y → ℂ
  openU : IsOpen U
  convexU : Convex ℝ U
  hol : AnalyticOnNhd ℂ G U
  same : ∀ x, D.toC x ∈ U → G (D.toC x) = F x

variable {F : X → ℝ} {x : X}

lemma chart [FiniteDimensional ℝ X] (hf : AnalyticAt ℝ F x) : ∃ H : D.Chart F, D.toC x ∈ H.U := by
  obtain ⟨G,hg,he⟩ := D.exists_local hf
  have ht := D.re.continuous.tendsto (D.toC x)
  rw [D.left] at ht
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp (hg.eventually_analyticAt.and (ht.eventually he))
  exact ⟨⟨ball (D.toC x) r,G,isOpen_ball,convex_ball _ _,fun _ h' => (h h').1,
    fun _ h' => by simpa [D.left] using (h h').2⟩,mem_ball_self hr⟩

lemma overlap (H G : D.Chart F) {y : Y} (hh : y ∈ D.tube H.U) (hg : y ∈ D.tube G.U) : H.G y = G.G y :=
  D.identity (H.openU.inter G.openU) (H.convexU.inter G.convexU) (H.hol.mono inter_subset_left)
    (G.hol.mono inter_subset_right) (fun x h => (H.same x h.1).trans (G.same _ h.2).symm)
    ⟨⟨hh.1,hg.1⟩,hh.2,hg.2⟩

open scoped Classical in
def extension (F : X → ℝ) (y : Y) := if h : ∃ H : D.Chart F, y ∈ D.tube H.U then h.choose.G y else 0

lemma on_chart (H : D.Chart F) {y : Y} (hy : y ∈ D.tube H.U) : D.extension F y=H.G y := by
  have he : ∃ H : D.Chart F, y ∈ D.tube H.U := ⟨H,hy⟩
  rw [extension,dite_eq_left he]
  exact D.overlap he.choose H he.choose_spec hy

theorem extended [FiniteDimensional ℝ X] (hf : AnalyticAt ℝ F x) :
    AnalyticAt ℂ (D.extension F) (D.toC x) ∧ D.extension F (D.toC x)=F x := by
  obtain ⟨H,hH⟩ := D.chart hf
  have ht := D.toC_mem.mpr hH
  have he : D.extension F =ᶠ[𝓝 (D.toC x)] H.G :=
    ((D.open_tube H.openU).eventually_mem ht).mono fun _ hx => D.on_chart H hx
  exact ⟨(H.hol _ hH).congr he.symm,he.self_of_nhds.trans (H.same x hH)⟩

end RealForm
end Hilbert16.Transfer

