module

public import Hilbert16.Flags.SeamReadiness
public import Hilbert16.Flags.SeamTests
public import Hilbert16.Flags.PilotLines
public import Hilbert16.Flags.VoyageReal
public import Hilbert16.Flags.StrongCharacter

@[expose] public section

/-! The physical realization need only agree with the scale
chart near its original ranges. On a wider domain we keep the
holomorphic representative and the least scale. -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α β ι : Type} [Fintype ι] {B : Box} {D : System α}
    {G : StateGraph D B} {m : Filter β} {l : Filter α} {L : Layout D.f l D.n}
    {bg : Fin (D.n+1) → (ι→ℂ) → ℂ} {y : ι→ℝ} {P : Profile D.n ι}
    {g : α→ℂ × (ι→ℂ)→ι→ℂ} {C : P.Columns B.Y}
    {view : B.X × B.Y → Point D.n (ι→ℂ)} {s : Filter (Point D.n (ι→ℂ))}
    {V : Tree D.n (ι→ℂ) (D.n+1)} {f : B.Scalar} {u : Exponent (D.n+1)}
    {M : ℝ} {O : Set (ComplexSpace B.Y)} {t : PanelGate l}
local notation "Y" => (ι→ℂ)
local notation "Z" => B.X × B.Y
local notation "a₀" => incline B.Y B.b
local notation "b" => P.ordinary L bg
local notation "ρ" => C.embed L bg y
local notation "J" => ρ '' O
local notation "G₀" => RealProfile.rawTriple L bg y P g b
local notation "F" => GateRegister.register (GateTriple.toGateRegister G₀) t

structure AxisGeometry (G : StateGraph D B) (L : Layout D.f l D.n) (bg : Fin (D.n+1)→Y→ℂ)
    (y : ι→ℝ) (P : Profile D.n ι) (g : α→ℂ × Y→Y) (C : P.Columns B.Y)
    (view : Z→Point D.n Y) (s : Filter (Point D.n Y)) : Prop where
  center : C.prj (Complexify.lift y)=incline B.Y B.b
  analytic : ∀ᶠ x in B.blurred,AnalyticAt ℝ view x
  reaches : Tendsto view B.blurred s
  states : ∀ R : ℝ,Tendsto (fun x => L.jointPoint bg x.1.1 (RealProfile.output g x))
    (RealProfile.moving l R ×ˢ 𝓝 y) s
  first : ∀ᶠ x in B.blurred,(view x).1 0=(G.W.Z (Fin.last D.n) x:ℂ)
  scales : ∀ᶠ x in B.nearby,∀ i,(view x).1 i=(G.W.Z i.rev x:ℂ)
  samples : ∃ a,Tendsto a B.blurred l ∧
    ∀ᶠ x in B.blurred,L.jointPoint bg (a x) (0,g (a x) (0,C.window y (incline B.Y x.2)))=view x

namespace AxisGeometry
variable (h : G.AxisGeometry L bg y P g C view s)
include h
lemma monomial (u : Exponent (D.n+1)) :
    powerFn u ∘ view =ᶠ[B.nearby] Complex.ofReal ∘ G.W.monomial u := by
  filter_upwards [h.scales] with x hx
  change Complex.exp (-∑ i : Fin (D.n+1),(ofLex u i:ℂ)*(view x).1 i.rev)=_
  simp [hx,Scales.monomial,Scales.charge,Finset.sum_apply]

omit h in
def normalized (view : Z→Point D.n Y) (V : Tree D.n Y (D.n+1)) (u : Exponent (D.n+1)) :=
  (V.root / powerFn u) ∘ view

lemma normal (hv : ∀ᶠ x in s,AnalyticAt ℂ V.root x)
    (hf : V.root ∘ view =ᶠ[B.nearby] Complex.ofReal ∘ f) (u : Exponent (D.n+1)) :
    (∀ᶠ x in B.blurred,AnalyticAt ℝ (normalized view V u) x) ∧
      (normalized view V u =ᶠ[B.nearby] Complex.ofReal ∘ G.W.normalize u f) := by
  constructor
  · filter_upwards [h.reaches.eventually hv,h.analytic] with x hx ha
    exact ((hx.div (analytic_powerFn _ u) (Complex.exp_ne_zero _)).restrictScalars (𝕜:=ℝ)).comp ha
  filter_upwards [hf,h.monomial u] with x hx he
  exact (congrArg₂ (·/·) hx he).trans (Complex.ofReal_div ..).symm

omit h [Fintype ι] in
lemma products {W : Fin (D.n+1)→β × ℂ→ℂ} {z : β × ℂ} {w : Point D.n (ι→ℂ)}
    (hw : ∀ i,W i z=w.1 i) (u : Exponent (D.n+1)) :
    Moving.products W (Moving.coefficients u) (Fin.last D.n) z=(powerFn u w)⁻¹ := by
  have he : Finset.Iic (Fin.last D.n)=Finset.univ := by ext j;simp [Fin.le_last]
  rw [Moving.products,he]
  change (∏ i : Fin (D.n+1), Complex.exp ((ofLex u i.rev:ℂ)*W i z)) =
    (Complex.exp (-∑ i : Fin (D.n+1),(ofLex u i:ℂ)*w.1 i.rev))⁻¹
  simp only [hw,Complex.exp_neg,inv_inv,Complex.exp_sum]
  simpa only [Fin.revPerm_apply,Fin.rev_rev] using
    (Equiv.prod_comp Fin.revPerm (fun j : Fin (D.n+1) => Complex.exp ((ofLex u j:ℂ)*w.1 j.rev)))

end AxisGeometry
end Hilbert16.Insertion.StateGraph

