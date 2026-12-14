module

public import Hilbert16.Flags.Intrinsic.Extension

@[expose] public section

/-! A chart enlarged with affine independent variables pulls its
entire generated differential algebra from the marked scalar inputs. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph.Enlarges
open Flags Elimination
variable {α β : Type} {D : System α} {E : System β} {B J : Box}
  {G : StateGraph D B} {H : StateGraph E J} (P : G.Enlarges H) {R : J.GermRing}

lemma weight (a : Exponent (D.n+1)) :
    ∃ b : Exponent (E.n+1),G.W.monomial a ∘ P.old =ᶠ[J.nearby] H.W.monomial b := by
  classical
  let b := toLex (fun k : Fin (E.n+1) => ∑ i : Fin (D.n+1), if k = (P.index i.rev).rev then ofLex a i else 0)
  refine ⟨b,?_⟩
  filter_upwards [eventually_all.mpr fun i => P.scale i] with z hz
  apply congrArg (fun x : ℝ => Real.exp (-x))
  simp only [Scales.charge,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,b,ofLex_toLex,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simpa only [comp_apply,Fin.rev_rev] using congrArg (ofLex a i * ·) (hz i.rev)

structure Receives (R : J.GermRing) : Prop where
  operates : R.Operates
  ordinary : ∀ {g : J.Y → ℝ},AnalyticAt ℝ g J.b → g ∘ Prod.snd ∈ R.ring
  power : ∀ a,H.W.monomial a ∈ R.ring
  seeds : ∀ f ∈ G.seeds,f ∘ P.old ∈ R.ring

variable {P} (h : P.Receives R)
include h

lemma Receives.contains : G.chart.Contains (G.chart.inputs R P.old P.ambient) where
  operates := Chart.inputs_operate P.ambient h.operates
  ordinary hg := h.ordinary (hg.comp_of_eq (P.affine.analytic _) P.base)
  powers a := by
    obtain ⟨b,hb⟩ := P.weight a
    exact R.germ (h.power b) hb.symm
  seeds := h.seeds

theorem Receives.pull {f : B.Scalar} (hf : f ∈ G.chart.generated.full) : f ∘ P.old ∈ R.full := by
  obtain ⟨_,hd⟩ := P.old_affine.derivative
  exact Chart.generated_lift P.ambient P.old_affine.analytic hd h.contains hf

omit h in
lemma keep (P : G.Enlarges H) (h : ∀ f ∈ G.seeds,f ∘ P.old ∈ H.seeds) :
    P.Receives H.chart.generated :=
  ⟨H.chart.generates.operates,H.chart.generates.ordinary,H.chart.generates.powers,
    fun _ hf => H.chart.generates.seeds _ (h _ hf)⟩

end Hilbert16.Insertion.StateGraph.Enlarges
