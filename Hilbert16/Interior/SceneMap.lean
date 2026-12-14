module

public import Hilbert16.Interior.SceneTrack
public import Hilbert16.Interior.ScenePartition

@[expose] public section

/-! # Realizing scalar data on ambient admissible domains -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Dulac

variable {α : Type} {U : Generic α} {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem inner_domain {p : E} {s : Set E} (h : s ∈ 𝓝 p) :
    ∃ A : Domain E, p ∈ A.U ∧ A.U ⊆ s := by
  obtain ⟨A,ha,_,hs⟩ := Bridge.inner_domain h
  exact ⟨A,ha,hs⟩

open Bridge (Formula Margins Code)

structure Realization (U : Generic α) (f : Point α → E) where
  param : FiniteSpace
  pick : α → param.X
  dom : Domain (param.X × Plane)
  read : param.X × Plane → E
  analytic : AnalyticOnNhd ℝ read dom.U
  margins : Margins dom
  formula : Formula dom.U read
  exactAt : ∀ᶠ x in U.tested, (pick x.1,x.2) ∈ dom.U ∧ read (pick x.1,x.2) = f x

def Realized (U : Generic α) (f : Point α → E) := Nonempty (Realization U f)

namespace Realized
variable {f k : Point α → E} {g : Point α → F} {v : E → F}

theorem congr (h : Realized U f) (he : f =ᶠ[U.tested] k) : Realized U k := by
  obtain ⟨A⟩ := h
  exact ⟨⟨A.param,A.pick,A.dom,A.read,A.analytic,A.margins,A.formula,(A.exactAt.and he).mono fun _ h => ⟨h.1.1,h.1.2.trans h.2⟩⟩⟩

theorem parameter (U : Generic α) (c : α → E) :
    Realized U (fun z => c z.1) :=
  ⟨⟨pack E,c,Domain.whole,Prod.fst,fun _ _ => analyticAt_fst,.whole,.first,.of_forall fun _ => ⟨mem_univ _,rfl⟩⟩⟩

theorem plane (U : Generic α) : Realized U Prod.snd :=
  ⟨⟨pack ℝ,fun _ => 0,Domain.whole,Prod.snd,fun _ _ => analyticAt_snd,.whole,.second,.of_forall fun _ => ⟨mem_univ _,rfl⟩⟩⟩

theorem map (h : Realized U f) (hc : Formula univ v) (hv : ∀ x, AnalyticAt ℝ v x) : Realized U (v ∘ f) := by
  obtain ⟨A⟩ := h
  exact ⟨⟨A.param,A.pick,A.dom,v ∘ A.read,fun x hx => (hv _).comp (A.analytic _ hx),
    A.margins,A.formula.map hc,A.exactAt.mono fun _ h => ⟨h.1,congrArg v h.2⟩⟩⟩

theorem positive (h : Realized U f) {b : E → ℝ} (hbc : Formula univ b) (hc : Formula {x | 0 < b x} v)
    (hb : ∀ x, AnalyticAt ℝ b x)
    (he : ∀ᶠ x in U.tested, 0 < b (f x)) (hv : ∀ x, 0 < b x → AnalyticAt ℝ v x) :
    Realized U (v ∘ f) := by
  obtain ⟨A⟩ := h
  let D := A.dom.restrict (b ∘ A.read) (fun _ h => (hb _).comp (A.analytic _ h))
  refine ⟨⟨A.param,A.pick,D,v ∘ A.read,fun x hx => (hv _ hx.2).comp (A.analytic _ hx.1),
    A.margins.restrict (A.formula.map hbc),hc.comp (A.formula.mono inter_subset_left) (fun _ h => h.2),?_⟩⟩
  filter_upwards [A.exactAt,he] with x h he
  exact ⟨⟨h.1,show 0 < b _ by rw [h.2]; exact he⟩,congrArg v h.2⟩

theorem compact (h : Realized U f) {p : E}
    (hf : Tendsto f U.tested (𝓝 p)) (hv : AnalyticAt ℝ v p) : Realized U (v ∘ f) := by
  obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.mp hv.eventually_analyticAt
  obtain ⟨c,hc,hs⟩ := Bridge.quad_radius (Metric.closedBall_mem_nhds p (half_pos hr))
  let b := fun x => c-Domain.quad (x-p)
  have hb (x) : AnalyticAt ℝ b x :=
    analyticAt_const.sub ((Domain.analytic_quad _).comp (analyticAt_id.sub analyticAt_const))
  have hp : 0 < b p := by simp [b,Domain.quad,hc]
  let V := {x | 0 < b x}
  have hV : IsOpen V := isOpen_lt continuous_const (continuous_iff_continuousAt.mpr fun x => (hb x).continuousAt)
  have hc' : closure V ⊆ Metric.closedBall p (r/2) :=
    closure_minimal (fun x hx => hs x (sub_pos.mp hx)) Metric.isClosed_closedBall
  have ha : AnalyticOnNhd ℝ v (closure V) := fun x hx =>
    hR (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp (hc' hx)).trans_lt (half_lt_self hr)))
  have hcode : Formula V v := Code.compact hV ((isCompact_closedBall ..).of_isClosed_subset isClosed_closure hc') ha
  exact h.positive ((Code.const c).sub ((Code.var.sub (.const p)).quad)) hcode hb
    (hf.eventually ((hb p).continuousAt (Ioi_mem_nhds hp))) (ha.mono subset_closure)

theorem pair (h : Realized U f) (k : Realized U g) : Realized U (fun z => (f z,g z)) := by
  obtain ⟨A⟩ := h
  obtain ⟨B⟩ := k
  let P := A.param.X × B.param.X
  let a := fun w : P × Plane => (w.1.1,w.2)
  let b := fun w : P × Plane => (w.1.2,w.2)
  have ha (x) : AnalyticAt ℝ a x := (analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd
  have hb (x) : AnalyticAt ℝ b x := (analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd
  let D := both (A.dom.pull a ha) (B.dom.pull b hb)
  have hA (U : Set (P × Plane)) : Formula U a := Code.first.fst.pair Code.second
  have hB (U : Set (P × Plane)) : Formula U b := Code.first.snd.pair Code.second
  have hm : Margins D := (A.margins.pull (ha := ha) (hA _)).both (B.margins.pull (ha := hb) (hB _))
  have hc := (A.formula.comp (hA D.U) (fun _ h => ((mem_both _ _ _).mp h).1)).pair
    (B.formula.comp (hB D.U) (fun _ h => ((mem_both _ _ _).mp h).2))
  refine ⟨⟨pack P,fun p => (A.pick p,B.pick p),D,fun x => (A.read (a x),B.read (b x)),?_,hm,hc,?_⟩⟩
  · intro x hx
    change P × Plane at x
    obtain ⟨h₁,h₂⟩ := (mem_both _ _ _).mp hx
    exact ((A.analytic _ h₁).comp (ha _)).prod ((B.analytic _ h₂).comp (hb _))
  filter_upwards [A.exactAt,B.exactAt] with z h₁ h₂
  exact ⟨(mem_both (A.dom.pull a ha) (B.dom.pull b hb) _).mpr ⟨h₁.1,h₂.1⟩,Prod.ext h₁.2 h₂.2⟩

end Realized
end Hilbert16.Interior.Scene
