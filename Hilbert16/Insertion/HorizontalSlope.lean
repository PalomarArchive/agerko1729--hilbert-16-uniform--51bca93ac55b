module

public import Hilbert16.Insertion.BoundedSlope

@[expose] public section

/-! Uniform Lipschitz bounds between points with equal free inputs. -/

noncomputable section
open Set Filter Function Metric Topology
namespace Hilbert16.Insertion.BoundedSlope
variable {X Y Z E : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {l : Filter X} {y : Y} {z : Z}

theorem horizontal {f : X × Y → E} (h : BoundedSlope (l ×ˢ 𝓝 y) f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ U ∈ l ×ˢ 𝓝 y, ∀ u ∈ U, ∀ v ∈ U, u.1 = v.1 →
      ‖f u - f v‖ ≤ M * ‖u - v‖ := by
  obtain ⟨M,hM,hb⟩ := h.bound
  obtain ⟨s,hs,t,ht,he⟩ := mem_prod_iff.mp (h.diff.and hb)
  obtain ⟨r,hr,hk⟩ := Metric.mem_nhds_iff.mp ht
  refine ⟨M,hM,_,prod_mem_prod hs (ball_mem_nhds _ hr),fun u hu v hv hh => ?_⟩
  let W := {u.1} ×ˢ ball y r
  have hd (w) (hw : w ∈ W) := he (a := w) ⟨(mem_singleton_iff.mp hw.1).symm ▸ hu.1,hk hw.2⟩
  exact ((convex_singleton u.1).prod (convex_ball y r)).norm_image_sub_le_of_norm_fderiv_le
    (fun w h => (hd w h).1) (fun w h => (hd w h).2) ⟨hh.symm,hv.2⟩ ⟨rfl,hu.2⟩

theorem horizontal_pair {f : (X × Y) × Z → E} (h : BoundedSlope ((l ×ˢ 𝓝 y) ×ˢ 𝓝 z) f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ U ∈ (l ×ˢ 𝓝 y) ×ˢ 𝓝 z, ∀ u ∈ U, ∀ v ∈ U, u.1.1 = v.1.1 →
      ‖f u - f v‖ ≤ M * ‖u - v‖ := by
  obtain ⟨M,hM,hb⟩ := h.bound
  obtain ⟨s,hs,t,ht,he⟩ := mem_prod_iff.mp (h.diff.and hb)
  obtain ⟨a,ha,b,hb,hh⟩ := mem_prod_iff.mp hs
  obtain ⟨r,hr,hk⟩ := Metric.mem_nhds_iff.mp ht
  obtain ⟨u,hu,hj⟩ := Metric.mem_nhds_iff.mp hb
  refine ⟨M,hM,_,prod_mem_prod (prod_mem_prod ha (ball_mem_nhds _ hu)) (ball_mem_nhds _ hr),
    fun i hi j hx heq => ?_⟩
  let W := ({i.1.1} ×ˢ ball y u) ×ˢ ball z r
  have hd (w) (hw : w ∈ W) := he (a := w)
    ⟨hh ⟨(mem_singleton_iff.mp hw.1.1).symm ▸ hi.1.1,hj hw.1.2⟩,hk hw.2⟩
  exact (((convex_singleton i.1.1).prod (convex_ball y u)).prod (convex_ball z r)).norm_image_sub_le_of_norm_fderiv_le
    (fun w h => (hd w h).1) (fun w h => (hd w h).2) ⟨⟨heq.symm,hx.1.2⟩,hx.2⟩ ⟨⟨rfl,hi.1.2⟩,hi.2⟩

end Hilbert16.Insertion.BoundedSlope
