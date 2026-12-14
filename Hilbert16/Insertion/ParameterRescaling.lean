module

public import Hilbert16.Insertion.ParameterTrial
public import Hilbert16.Insertion.ParameterRecord

@[expose] public section

/-! Rescaling when the mass on the original centre already has a unit. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.Parameter.Solution
open Elimination Box Flags
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {a : Exponent (D.n+1)} {A : B.Axis} {F : B.Scalar} {m : ℕ} {S : Site G.chart F A m}
  {P : Parameter} (V : P.Solution G a S.C) {K : GraphRules}

set_option maxHeartbeats 700000 in
theorem rescaling (W : K.WidthRules) (hg : K.good G) (hf : F ∈ K.algebra G.chart)
    (hJ : K.good V.H) (hp : ∀ f ∈ K.algebra G.chart, f ∘ V.project ∈ K.algebra V.H.chart)
    {c : ℝ} (hpos : 0 < c)
    (hc : Tendsto (fun p => S.C.H p / baseWidth S.C G a p ^ (2*m.factorial)) A.rest.ranges (𝓝 c)) :
    Nonempty ((K.language Conditioned.records).Rescaling S) := by
  let J := (P.axis A).rest
  let R := V.calibrated
  have ha := W.tame G hg
  have hb := W.slope (GraphRules.Signed.intro G hg (K.jet G hg hf (m-1) A.dir))
    (Box.bounded_of_limit (A.root_contact S.C).base)
  have ht := V.bounded ha hb hc
  have hh := V.hit_mass ha hb hc
  have hu := V.small.comp J.hits
  have he := V.normal W hJ hp hf
  have hd := he.differentiated
  have hr : K.Pull G.chart V.H.chart V.range.change := V.pull W hJ hp
  refine ⟨⟨V.H.chart,R,V.range,P.trial A,V.reference ha hb hc hpos,ht,hd,he,V.compatible,?_,
    V.monomial,hu,⟨c,hpos,hh⟩,?_⟩⟩
  · intro L hL
    have hk : (L.pull P.inc.tendsto_atTop).Visible (fun i => V.width (J.atHit i)^(2*m.factorial)) := by
      refine (hL.pull P.inc.tendsto_atTop).factor (Floor.moderate_of_limit hh) ?_
      exact Eventually.of_forall fun i => (div_mul_cancel₀ _ (pow_ne_zero _ (V.positive _).ne')).symm
    exact ⟨V.conditioned ha hb (hk.of_pow (by positivity) hu),hr⟩
  intro L hL
  obtain ⟨g,_,hl⟩ := hd.bounded ht
  have hk : (L.pull P.inc.tendsto_atTop).Visible (fun i => V.width (J.atHit i)^m) := by
    refine (hL.pull P.inc.tendsto_atTop).factor (Floor.moderate_of_limit (hl.values.comp J.hits)) ?_
    exact R.atHits.mono fun _ hi => hi.trans (mul_comm _ _)
  exact ⟨V.conditioned ha hb (hk.of_pow (by have := S.C.order; omega) hu),hr⟩

end Hilbert16.Insertion.Parameter.Solution
