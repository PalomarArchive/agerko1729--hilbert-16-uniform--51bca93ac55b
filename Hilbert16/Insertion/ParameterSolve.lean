module

public import Hilbert16.Insertion.ParameterTarget
public import Hilbert16.Insertion.SimpleRoot

@[expose] public section

/-! Solving for the old transverse state in terms of the bounded ratio. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.Parameter
open Elimination Box Flags
variable {α : Type} {D : System α} {B : Box} {A : B.Axis} {F : B.Scalar} {m : ℕ}
  (P : Parameter) (G : StateGraph D B) (a : Exponent (D.n+1)) (C : A.Contacts F m)

structure Solution where
  pos : 0 < a
  eqn : ∀ᶠ i in atTop, P.target G a (pivot C) ((P.box B).atHit i) = 0
  Z : (P.axis A).Simple (P.target G a (pivot C))
  H : StateGraph D (P.axis A).rest
  agrees : H.push =ᶠ[(P.axis A).rest.nearby] (P.graph G).push ∘ ZeroGraph.embed Z
  slope : BoundedSlope (P.box B).ranges (P.target G a (pivot C))

namespace Solution
variable {P G a C} (V : P.Solution G a C)

abbrev embed := ZeroGraph.embed V.Z
def project := P.old B ∘ V.embed
def width := G.W.monomial a ∘ V.project
def height := P.offset G a ∘ V.embed
def input := fun z => (P.lower A z,V.height z)

theorem height_eq (z) : V.height z = V.width z * z.2.2 := by
  change V.width z * (0 + z.2.2) = _
  rw [zero_add]

theorem same : ∀ᶠ z in (P.axis A).rest.ranges, pivot C ∘ V.project =ᶠ[𝓝 z] V.height :=
  (ZeroGraph.vanishes V.Z).mono fun _ hz => hz.mono fun _ hh => sub_eq_zero.mp hh

theorem hit : ∀ᶠ i in atTop, V.project ((P.axis A).rest.atHit i) = B.atHit (P.σ i) :=
  (ZeroGraph.anchor V.Z V.eqn).mono fun _ h => congrArg (P.old B) h

theorem mono (b : Exponent (D.n+1)) :
    V.H.W.monomial b =ᶠ[(P.axis A).rest.nearby] G.W.monomial b ∘ V.project := by
  rw [V.H.mono,G.mono]
  exact V.agrees.fun_comp (D.W.monomial b)

theorem goes : Tendsto V.project (P.axis A).rest.ranges B.ranges :=
  (P.goes B).comp (ZeroGraph.goes V.Z)

theorem smooth : ∀ᶠ z in (P.axis A).rest.ranges, AnalyticAt ℝ V.project z :=
  (ZeroGraph.analytic V.Z).mono fun _ h => ((P.old B).analyticAt _).comp h

theorem small : Tendsto V.width (P.axis A).rest.ranges (𝓝 0) := (G.W.small V.pos _).comp V.goes

end Solution
variable {K : GraphRules} (W : K.WidthRules) (U : K.Parameters)
include W U

set_option maxHeartbeats 600000 in
theorem solve_full (hg : K.good G) (hf : F ∈ K.algebra G.chart) (ha : 0 < a)
    (hu : ∀ᶠ i in atTop, P.u i = A.w F m (P.σ i) / G.W.monomial a (B.atHit (P.σ i))) :
    ∃ V : P.Solution G a C, K.good V.H ∧ K.Section (P.graph G) V.H V.Z ∧
      ∀ f ∈ K.algebra G.chart, f ∘ V.project ∈ K.algebra V.H.chart := by
  let H := P.axis A
  let f := pivot C
  let Y := P.target G a f
  obtain ⟨hp,hh⟩ := U G hg P
  have hk := K.jet G hg hf (m-1) A.dir
  have hY : Y ∈ K.algebra (P.graph G).chart := (K.algebra _).sub_mem (hh _ hk) (P.offset_mem G a hp)
  have ht := A.root_contact C
  obtain ⟨c,hc,hd⟩ := ht.simple
  have hd' := hd.comp A.put_limit
  rw [A.jets] at hd'
  have h₁ := P.target_first G a A hp ha (K.analytic G hg hk) hd'
  have h₀ : Tendsto Y (P.box B).ranges (𝓝 0) := by
    have hx := (ht.base.comp (P.goes B)).sub (P.offset_limit G a hp ha).values
    rw [sub_zero] at hx
    exact hx
  have hv : ∀ᶠ z in H.rest.ranges ×ˢ 𝓝 H.t, AnalyticAt ℝ (H.field Y) z :=
    (H.put_limit.eventually (K.analytic _ hp hY)).mono fun z hz => hz.comp (H.analytic z)
  have he : Nonempty (H.Simple Y) := by
    have hx : Tendsto (vertical (H.field Y) 0) (H.rest.ranges ×ˢ 𝓝 H.t) (𝓝 0) := by
      rw [vertical_zero]; exact h₀.comp H.put_limit
    simpa only [vertical_zero,Nat.sub_self] using contact one_pos hc hv h₁ hx
  obtain ⟨Z⟩ := he
  obtain ⟨J,hJ,_,_,hj,hr⟩ := W.simple_graph hp hY Z h₀ hc h₁
  have hy : ∀ᶠ i in atTop, Y ((P.box B).atHit i) = 0 := by
    filter_upwards [hu] with i hi
    change pivot C (B.atHit (P.σ i)) - G.W.monomial a (B.atHit (P.σ i)) * P.u i = 0
    rw [hi,mul_div_cancel₀ _ (G.W.pos _ _).ne',read_pivot,sub_self]
  let V : P.Solution G a C := ⟨ha,hy,Z,J,hj,W.slope (.intro _ hp hY) (Box.bounded_of_limit h₀)⟩
  exact ⟨V,hJ,⟨ZeroGraph.root Z h₀ hc h₁,hr⟩,fun _ hs => hr _ (hh _ hs)⟩

theorem solve (hg : K.good G) (hf : F ∈ K.algebra G.chart) (ha : 0 < a)
    (hu : ∀ᶠ i in atTop, P.u i = A.w F m (P.σ i) / G.W.monomial a (B.atHit (P.σ i))) :
    ∃ V : P.Solution G a C, K.good V.H ∧ ∀ f ∈ K.algebra G.chart, f ∘ V.project ∈ K.algebra V.H.chart := by
  obtain ⟨V,hJ,_,ht⟩ := P.solve_full G a C W U hg hf ha hu
  exact ⟨V,hJ,ht⟩

end Hilbert16.Insertion.Parameter
