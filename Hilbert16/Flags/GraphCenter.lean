module

public import Hilbert16.Flags.GraphLanguage
public import Hilbert16.Flags.RegularPull

@[expose] public section

/-! The derivative center is a regular scalar graph equation. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination.Box.Axis
open Scales
variable {B : Box} (A : B.Axis) {F : B.Scalar} {m : ℕ}

def dir := A.e (0,1)
def unpack (p : B.X × B.Y) := ((p.1,(A.coords p.2).1),(A.coords p.2).2)
def plan (u : A.rest.Scalar) (p : A.rest.X × A.rest.Y) := A.put (p,u p)
def flat (v : A.rest.X × A.rest.Y) := (v.1,A.e (v.2,0))

lemma unpack_limit : Tendsto A.unpack B.ranges (A.rest.ranges ×ˢ 𝓝 A.t) := by
  have he : Continuous A.coords := A.e.symm.continuous.comp (continuous_id.sub continuous_const)
  have ha := (he.continuousAt (x := B.b)).tendsto.comp (tendsto_snd : Tendsto Prod.snd B.ranges (𝓝 B.b))
  exact (tendsto_fst.prodMk ha.fst_nhds).prodMk ha.snd_nhds

@[simp] lemma put_unpack (p) : A.put (A.unpack p) = p := Prod.ext rfl (A.read_coords _)

lemma jets (k : ℕ) : Scales.jet F k A.dir ∘ A.put = vertical (A.field F) k := by
  funext p; exact A.axial_vertical (fun y => F (p.1.1,y)) p.1.2 p.2 k

lemma jets_limit {k : ℕ} {c : ℝ} (h : Tendsto (vertical (A.field F) k) (A.rest.ranges ×ˢ 𝓝 A.t) (𝓝 c)) :
    Tendsto (Scales.jet F k A.dir) B.ranges (𝓝 c) := by
  rw [← A.jets] at h
  exact (h.comp A.unpack_limit).congr' (Eventually.of_forall fun p => by simp)

lemma plan_diff {u : A.rest.Scalar} {p} (ha : DifferentiableAt ℝ u p) (v : A.rest.X × A.rest.Y) :
    fderiv ℝ (A.plan u) p v = A.flat v + diff u v p • (0,A.dir) := by
  have hh := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk
    ((A.e.hasFDerivAt.comp p (hasFDerivAt_snd.prodMk ha.hasFDerivAt)).const_add A.origin)
  change HasFDerivAt (A.plan u) _ p at hh
  rw [hh.fderiv]
  change (v.1,A.e (v.2,diff u v p)) = (v.1,A.e (v.2,0)) + diff u v p • (0,A.e (0,1))
  apply Prod.ext
  · simp
  change A.e _ = A.e _ + diff u v p • A.e _
  rw [← map_smul,← map_add]
  simp

structure RootGraph (K : B.Scalar) (u : A.rest.Scalar) : Prop where
  limit : Tendsto u A.rest.ranges (𝓝 A.t)
  analytic : ∀ᶠ p in A.rest.ranges, AnalyticAt ℝ u p
  zero : K ∘ A.plan u =ᶠ[A.rest.nearby] 0
  base : Tendsto K B.ranges (𝓝 0)
  simple : ∃ c : ℝ, c ≠ 0 ∧ Tendsto (Scales.jet K 1 A.dir) B.ranges (𝓝 c)

lemma root_contact (C : A.Contacts F m) : A.RootGraph (Scales.jet F (m-1) A.dir) C.base := by
  have hm := C.order
  have hu : ∀ᶠ p in A.rest.ranges, (p,0) ∈ C.chart.U :=
    (tendsto_id.prodMk tendsto_const_nhds).eventually C.chart.large
  refine ⟨C.base_limit,?_,?_,A.jets_limit (C.low _ (by omega)),C.g,C.nonzero,?_⟩
  · filter_upwards [hu] with p hp
    exact (C.chart.box.analytic_root _ hp).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  · apply eventually_bind.mpr
    filter_upwards [hu] with p hp
    have he : ∀ᶠ q in 𝓝 p, (q,0) ∈ C.chart.U :=
      (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (C.chart.box.openSet.mem_nhds hp)
    filter_upwards [he] with q hq
    exact (congrFun (A.jets (m-1)) (q,C.base q)).trans (C.chart.apply_restore hq)
  apply A.jets_limit
  have he : A.field (Scales.jet F (m-1) A.dir) = vertical (A.field F) (m-1) := A.jets _
  rw [he]
  have ht : vertical (vertical (A.field F) (m-1)) 1 = vertical (A.field F) m := by
    funext p
    change iteratedDeriv 1 (iteratedDeriv (m-1) (fun t => A.field F (p.1,t))) p.2 = _
    rw [iteratedDeriv_one,← iteratedDeriv_succ,show m-1+1=m by omega]; rfl
  rw [ht]
  exact C.top

namespace RootGraph
variable {A} {K : B.Scalar} {u : A.rest.Scalar} (h : A.RootGraph K u)
include h

lemma plan_analytic : ∀ᶠ p in A.rest.ranges, AnalyticAt ℝ (A.plan u) p :=
  h.analytic.mono fun _ hp => (A.analytic _).comp (analyticAt_id.prod hp)

lemma plan_goes : Tendsto (A.plan u) A.rest.ranges B.ranges := A.put_limit.comp (tendsto_id.prodMk h.limit)

lemma nearby : Tendsto (A.plan u) A.rest.nearby B.nearby :=
  Box.nearby_map h.plan_goes (h.plan_analytic.mono fun _ hp => hp.continuousAt)

lemma near_limit : Tendsto u A.rest.nearby (𝓝 A.t) :=
  Box.tendsto_nearby h.limit (h.analytic.mono fun _ hp => hp.continuousAt)

end RootGraph
end Hilbert16.Elimination.Box.Axis


