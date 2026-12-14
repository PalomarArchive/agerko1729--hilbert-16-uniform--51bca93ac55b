module

public import Hilbert16.Insertion.Parameter
public import Hilbert16.Insertion.ShiftRoot

@[expose] public section

/-! A transverse target given by a monomial times a bounded input. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion
open Elimination Box Flags
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B} {K : GraphRules}

def GraphRules.Parameters (K : GraphRules) : Prop :=
  ∀ {α D B} (G : StateGraph (α := α) D B), K.good G → ∀ P : Parameter,
    K.good (P.graph G) ∧ ∀ f ∈ K.algebra G.chart, f ∘ P.old B ∈ K.algebra (P.graph G).chart

theorem GraphRules.weight (hg : K.good G) (a : Exponent (D.n+1)) : G.W.monomial a ∈ K.algebra G.chart := by
  have he : G.W.normalize (-a) 1 = G.W.monomial a := by
    funext z
    simp [Scales.normalize,Scales.monomial,Scales.charge_neg,Real.exp_neg]
  rw [← he]
  exact K.normalize G hg (K.algebra _).one_mem _

namespace Parameter
variable (P : Parameter) (G : StateGraph D B) (a : Exponent (D.n+1))

def scale := G.W.monomial a ∘ P.old B
def offset : (P.box B).Scalar := fun q => P.scale G a q * P.value B q
def target (f : B.Scalar) := f ∘ P.old B - P.offset G a

theorem scale_eq : P.scale G a = (P.graph G).W.monomial a := by
  rw [scale,G.mono,(P.graph G).mono]; rfl

theorem offset_mem (hg : K.good (P.graph G)) : P.offset G a ∈ K.algebra (P.graph G).chart := by
  have he : P.scale G a ∈ K.algebra (P.graph G).chart := by rw [P.scale_eq]; exact K.weight hg a
  have hu := K.ordinary (P.graph G) hg (g := Prod.snd) analyticAt_snd
  exact (K.algebra _).mul_mem he hu

theorem offset_limit (hg : K.good (P.graph G)) (ha : 0 < a) :
    (P.box B).Limits (P.offset G a) (fun _ => 0) := by
  have hh := (GraphRules.Signed.intro (P.graph G) hg (P.offset_mem G a hg)).differentiated
  refine hh.limits analyticAt_const (Eventually.of_forall fun y => ?_)
  have hv : Tendsto (P.value B) (B.free ×ˢ 𝓝 y) (𝓝 y.2) :=
    (continuous_snd.tendsto y).comp tendsto_snd
  have hs := ((P.graph G).W.small ha y).mul hv
  rw [zero_mul,← P.scale_eq] at hs
  exact hs

variable (A : B.Axis) {f : B.Scalar} {c : ℝ}

theorem target_first (hg : K.good (P.graph G)) (ha : 0 < a)
    (hf : ∀ᶠ z in B.ranges, AnalyticAt ℝ f z)
    (hd : Tendsto (vertical (A.field f) 1) (A.rest.ranges ×ˢ 𝓝 A.t) (𝓝 c)) :
    Tendsto (vertical ((P.axis A).field (P.target G a f)) 1)
      ((P.axis A).rest.ranges ×ˢ 𝓝 (P.axis A).t) (𝓝 c) := by
  let H := P.axis A
  have ht : Tendsto (fun z : ((B.X × H.E) × ℝ) => (P.lower A z.1,z.2))
      (H.rest.ranges ×ˢ 𝓝 H.t) (A.rest.ranges ×ˢ 𝓝 A.t) :=
    ((P.lower_goes A).comp tendsto_fst).prodMk tendsto_snd
  have ho := P.offset_limit G a hg ha
  have hu : Tendsto (vertical (H.field (P.offset G a)) 1) (H.rest.ranges ×ˢ 𝓝 H.t) (𝓝 0) := by
    have hh : H.profile (fun _ => 0) = (fun _ => 0) := rfl
    simpa [hh,Elimination.jet] using H.vertical_limit ho 1
  have hh := (hd.comp ht).sub hu
  rw [sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards [H.put_limit.eventually ((P.goes B).eventually hf),H.put_limit.eventually ho.analytic] with z h h'
  have hv := (h.comp ((P.old B).analyticAt _)).differentiableAt
  have hx := h'.differentiableAt
  change vertical (H.field (f ∘ P.old B)) 1 z - vertical (H.field (P.offset G a)) 1 z =
    vertical (H.field (f ∘ P.old B - P.offset G a)) 1 z
  rw [H.first_jet (hv.sub hx),H.first_jet hv,H.first_jet hx,fderiv_sub hv hx]
  rfl

end Parameter
end Hilbert16.Insertion
