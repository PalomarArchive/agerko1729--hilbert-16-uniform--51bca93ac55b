module

public import Hilbert16.Insertion.ParameterInverse

@[expose] public section

/-! The geometric and algebraic records of the bounded change of variables. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.Parameter.Solution
open Elimination Box Flags
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {a : Exponent (D.n+1)} {A : B.Axis} {F : B.Scalar} {m : ℕ} {C : A.Contacts F m}
  {P : Parameter} (V : Parameter.Solution P G a C)


theorem rank_eq (_V : P.Solution G a C) : rank (P.axis A).rest = rank B := by
  have h (J : Box) : rank J = Module.finrank ℝ J.X + J.dim := Module.finrank_prod
  rw [h,h,P.dim]

theorem conditioned (hg : G.Tame) (hf : BoundedSlope B.ranges (pivot C)) {L : HitFloor}
    (hv : (L.pull P.inc.tendsto_atTop).Visible (V.width ∘ (P.axis A).rest.atHit)) : Conditioned V.range.change L := by
  have he : ∀ᶠ z in (P.axis A).rest.ranges, V.range.change.map =ᶠ[𝓝 z] V.project := eventually_bind.mp V.germ
  have ha : BoundedSlope (P.axis A).rest.ranges V.project := (ZeroGraph.slope V.Z V.slope).map (P.old B)
  refine ⟨V.rank_eq,V.goes.congr' (V.germ.symm.filter_mono (P.axis A).rest.ranges_le_nearby),
    ⟨ContinuousLinearMap.id ℝ _,fun _ => rfl⟩,?_,ha.germ he,?_⟩
  · exact (V.smooth.and he).mono fun _ h => h.1.congr h.2.symm
  exact (V.inverse_bound hg hf hv).congr (((P.axis A).rest.hits.eventually he).mono fun _ h => h.fderiv_eq.symm) .rfl

theorem factor (b : Exponent (D.n+1)) {f : (P.axis A).rest.Scalar}
    (h : V.H.W.monomial b =ᶠ[(P.axis A).rest.nearby] f) : V.H.chart.Monomial f :=
  (show V.H.chart.Monomial (V.H.W.monomial b) from ⟨b,V.H.chart.basic b⟩).congr
    (((P.axis A).rest.slice_limit _).eventually (h.filter_mono (P.axis A).rest.ranges_le_nearby))

theorem compatible : G.chart.Compatible V.H.chart V.range.change :=
  fun b => V.factor b ((V.mono b).trans (V.germ.symm.fun_comp (G.W.monomial b)))

theorem monomial : V.H.chart.Monomial V.calibrated.width := V.factor a (V.mono a)

variable {K : GraphRules} (W : K.WidthRules) (hg : K.good V.H)
  (hp : ∀ f ∈ K.algebra G.chart, f ∘ V.project ∈ K.algebra V.H.chart)
include W hg hp

theorem pull : K.Pull G.chart V.H.chart V.range.change :=
  fun {f} hf => .intro V.H hg (W.germ (hp f hf.mem) (V.germ.symm.fun_comp f))

theorem normal (hf : F ∈ K.algebra G.chart) : K.Signed V.H.chart V.calibrated.field := by
  refine .intro V.H hg (W.germ (K.normalize V.H hg (hp _ hf) (m • a)) ?_)
  filter_upwards [V.germ,V.mono a] with z hz hm
  change F (V.project z) / V.H.W.monomial (m • a) z = F (V.calibrated.project z) / V.width z^m
  rw [hz,Scales.monomial_nat,Pi.pow_apply,hm]; rfl

end Hilbert16.Insertion.Parameter.Solution
