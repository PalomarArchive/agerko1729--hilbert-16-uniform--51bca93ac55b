module

public import Hilbert16.Insertion.ParameterEstimates

@[expose] public section

/-! Comparison at the base and throughout the limiting transverse line. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.Parameter.Solution
open Elimination Box Flags
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {a : Exponent (D.n+1)} {A : B.Axis} {F : B.Scalar} {m : ℕ} {C : A.Contacts F m}
  {P : Parameter} (V : Parameter.Solution P G a C)


theorem at_base : V.Trial id (P.axis A).rest.ranges P.c := by
  have ht := (continuous_snd.tendsto (P.axis A).rest.b).comp
    (show Tendsto Prod.snd (P.axis A).rest.ranges (𝓝 (P.axis A).rest.b) from tendsto_snd)
  rw [P.base A] at ht
  exact ⟨P.lower_goes A,V.small,ht,V.germ.filter_mono (P.axis A).rest.ranges_le_nearby⟩

abbrev sample (_V : P.Solution G a C) (v : ℝ) (i : ℕ) : (P.axis A).rest.X × (P.axis A).rest.Y :=
  (B.x (P.σ i),A.y (P.σ i),v)

theorem on_line (v : ℝ) : Axis.Calibrated.trial (P.trial A) v = V.sample v := by
  funext i
  change (B.x (P.σ i),(P.trial A).read (((P.trial A).coords ((P.axis A).rest.y i)).1,v)) = _
  rw [P.coords,P.anchor,P.read]

theorem trials : ∀ᶠ v in 𝓝 (P.trial A).t, V.Trial (V.sample v) atTop v := by
  let J := (P.axis A).rest
  have h : ∀ᶠ y in 𝓝 J.b, ∀ᶠ q in J.free ×ˢ 𝓝 y,
      V.H.W.monomial a q = V.width q ∧ V.calibrated.project q = V.project q :=
    Box.ordinary_near (((V.mono a).and V.germ).filter_mono J.ranges_le_nearby)
  have ht : (P.trial A).t = P.c := by rw [Axis.t,P.coords,P.base]
  have hb : Tendsto (fun v => (A.b,v)) (𝓝 (P.trial A).t) (𝓝 J.b) := by
    rw [ht,show J.b = _ from P.base A]
    exact tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [hb.eventually h] with v hv
  have hp : Tendsto (V.sample v) atTop (J.free ×ˢ 𝓝 (A.b,v)) :=
    (B.hx.comp P.inc.tendsto_atTop).prodMk ((A.rest.hy.comp P.inc.tendsto_atTop).prodMk_nhds tendsto_const_nhds)
  refine ⟨A.rest.hits.comp P.inc.tendsto_atTop,?_,tendsto_const_nhds,(hp.eventually hv).mono fun _ h => h.2⟩
  exact ((V.H.W.small V.pos _).comp hp).congr' ((hp.eventually hv).mono fun _ h => h.1)

variable (hg : G.Tame) (hf : BoundedSlope B.ranges (pivot C))
  {c : ℝ} (hc : Tendsto (fun p => C.H p / baseWidth C G a p ^ (2*m.factorial)) A.rest.ranges (𝓝 c))
include hg hf hc

theorem bounded : (P.axis A).rest.BoundedValues V.calibrated.field := by
  have hh := V.at_base.mass hg hf hc
  obtain ⟨M,hM⟩ := C.divided_bound (P.lower_goes A) V.small (Eventually.of_forall fun z => (V.positive z).ne')
    V.at_base.value (hh.eventually (eventually_le_nhds (lt_add_one c)))
  apply Box.bounded_slice (M := M)
  filter_upwards [((P.axis A).rest.slice_limit _).eventually hM] with z hz
  let t := (P.axis A).rest.slice z
  change |A.field F (C.chart.restore (P.lower A t,V.height t)) / V.width t^m| ≤ M
  rw [V.height_eq]; exact hz

theorem hit_mass : Tendsto (fun i => C.H (A.rest.atHit (P.σ i)) /
    V.width ((P.axis A).rest.atHit i)^(2*m.factorial)) atTop (𝓝 c) := by
  have ht := (V.at_base.mass hg hf hc).comp (P.axis A).rest.hits
  have he (i) : P.lower A ((P.axis A).rest.atHit i) = A.rest.atHit (P.σ i) := by
    change (B.x (P.σ i),((P.axis A).rest.y i).1) = _
    rw [P.anchor]; rfl
  simp only [comp_def,id_eq,he] at ht
  exact ht

def reference (hpos : 0 < c) : V.calibrated.Reference (P.trial A) where
  param := A.rest.atHit ∘ P.σ
  scale := baseWidth C G a ∘ A.rest.atHit ∘ P.σ
  lower := c/2
  upper := c+1
  positive := half_pos hpos
  large := A.rest.hits.comp P.inc.tendsto_atTop
  small := by
    have ht := V.at_base.base_small.comp (P.axis A).rest.hits
    refine ht.congr' ?_
    filter_upwards [V.input_hit] with i hi
    exact congrArg (fun p => baseWidth C G a p.1) hi
  mass := (hc.comp (A.rest.hits.comp P.inc.tendsto_atTop)).eventually (Icc_mem_nhds (half_lt_self hpos) (lt_add_one c))
  relative := by
    filter_upwards [V.trials] with v hv
    rw [V.on_line v]
    exact hv.relative hg hf
  error := by
    filter_upwards [V.trials] with v hv
    rw [V.on_line v]
    exact hv.error hg hf hc

end Hilbert16.Insertion.Parameter.Solution
