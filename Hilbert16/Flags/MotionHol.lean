module

public import Hilbert16.Flags.ShiftProxy

@[expose] public section

/-! The translated transfer germ stays analytic at the
represented moving real inputs. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type*} {Y : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [LocallyCompactSpace Y]
  {bg : Fin (n+1) → Y → ℂ} {y : Y} {F : Point n Y → ℂ} {g : Y → ℂ}

theorem Displaced.analytic_near (h : L.Displaced bg y F g) :
    ∀ᶠ w in L.interiorFilter bg y ×ˢ 𝓝 (0:Point n Y), AnalyticAt ℂ F (w.1 + w.2) := by
  obtain ⟨D,hd,he,_⟩ := h
  have ht := L.interiorFilter_append bg y (0 : Point n Y)
  obtain ⟨U,hU,V,hV,h⟩ := mem_prod_iff.mp (ht.eventually (hd.core.at_base.2.1.and he))
  filter_upwards [tendsto_fst.eventually hU,tendsto_snd.eventually (eventually_eventually_nhds.mpr hV)] with w hw hv
  let x := w.1
  let t := w.2
  have hu : AnalyticAt ℂ (fun v : Point n Y => (x.1,x.2,v)) t :=
    analyticAt_const.prod (analyticAt_const.prod analyticAt_id)
  have ha := (h (a := w) ⟨hw,hv.self_of_nhds⟩).1
  have hh : AnalyticAt ℂ (fun v => F (x+v)) t :=
    (ha.comp_of_eq hu rfl).congr (hv.mono fun v hv => (h (a := (x,v)) ⟨hw,hv⟩).2)
  have hz : AnalyticAt ℂ (fun w : Point n Y => w-x) (x+t) := analyticAt_id.sub analyticAt_const
  exact (hh.comp_of_eq hz (by abel)).congr (Eventually.of_forall fun z => congrArg F ((add_comm x (z-x)).trans (sub_add_cancel z x)))

end Hilbert16.Flags.Layout

namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Box.GermRing Transfer
variable {α : Type} {D : System α} {B : Box}
  (G : StateGraph D B) {H : StateGraph D B} {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ}

lemma point_analytic : ∀ᶠ w in B.nearby, AnalyticAt ℝ (G.pointAt (incline B.Y) Prod.snd) w := by
  apply eventually_bind.mpr
  filter_upwards [G.scales_analytic] with w hw
  exact ((AnalyticAt.pi fun i : Fin (D.n+1) => (Complex.ofRealCLM.analyticAt _).comp (hw i.rev)).prod
    (((incline B.Y).analyticAt _).comp analyticAt_snd)).eventually_analyticAt

variable {G} (P : G.Approximates H bg)
include P

lemma Approximates.point_shift : Tendsto (G.pointAt (incline B.Y) Prod.snd - H.pointAt (incline B.Y) Prod.snd)
    B.nearby (𝓝 0) := by
  let v := fun w (i : Fin (D.n+1)) => ((G.W.Z i.rev w - H.W.Z i.rev w : ℝ):ℂ)
  have ht : Tendsto v B.nearby (𝓝 0) := tendsto_pi_nhds.mpr fun i =>
    Complex.continuous_ofReal.continuousAt.tendsto.comp (P.small i.rev)
  refine (ht.prodMk_nhds (tendsto_const_nhds (x := (0:ComplexSpace B.Y)))).congr' (.of_forall fun w => ?_)
  exact Prod.ext (funext fun _ => Complex.ofReal_sub _ _) (sub_self _).symm

lemma Approximates.action_analytic {F : Point D.n (ComplexSpace B.Y) → ℂ} {u : ComplexSpace B.Y → ℂ}
    (h : D.M.UniformAction (incline B.Y B.b) F u) :
    ∀ᶠ w in B.nearby, AnalyticAt ℂ F (G.pointAt (incline B.Y) Prod.snd w) := by
  have ha := (P.linked.probe.interior.prodMk P.point_shift).eventually (h.displaced P.linked.analytic).analytic_near
  filter_upwards [ha] with w hw
  simpa only [Pi.sub_apply,add_sub_cancel] using hw

end Hilbert16.Insertion.StateGraph


