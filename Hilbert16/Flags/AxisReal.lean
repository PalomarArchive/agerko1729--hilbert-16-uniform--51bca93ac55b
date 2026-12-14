module

public import Hilbert16.Flags.AxisAnalytic
public import Hilbert16.Flags.AxisRadial

@[expose] public section

/-! Uniform real tests on the wider domain of free parameters.
The normalized field uses the actual lifted scales, which
agree with the graph scales on its original domain. -/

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

namespace AxisGeometry
variable [l.NeBot] (h : G.AxisGeometry L bg y P g C view s)
    (hr : RealProfile.Readiness L bg y P g M) (hv : ((RealProfile.rawTriple L bg y P g (P.ordinary L bg)).register t).panel.Fits (C.embed L bg y '' O) V)
    (ho : O ∈ 𝓝 (incline B.Y B.b))
include h hr hv ho

theorem read (ha : ∀ᶠ x in s,AnalyticAt ℂ V.root x) (d : ℕ) (u : Exponent (D.n+1)) :
    Nonempty (G.ReadSeam V ρ O d u (normalized view V u)) := by
  have : B.blurred.NeBot := (B.hits.mono_right B.ranges_le_blurred).neBot
  obtain ⟨a,h₁,h₂⟩ := h.samples
  let q (x : Z) (z : ℂ) := radial B.b (x.2-B.b) (Complex.exp (-z))
  let φ (x : Z) (z : ℂ) := C.window y (q x z)
  have he (x : Z) : q x 0 = incline B.Y x.2 := by simp [q,radial]
  have hφ (R : ℝ) : RealProfile.Pilot B.blurred R y φ :=
    RealProfile.Pilot.ordinary_line C h.center tendsto_snd R
  obtain ⟨A,B',U,R,T,W,X,ht,h₃,hd,hb,hx,hw,hv',ht'⟩ := hr.travel hv (h.domain hr ho) h₁ hφ d
  let S : Survey (D:=D) B.blurred J V := ⟨l,inferInstance,L,A,R,U,2,some 0,T,W,X,ht⟩
  have hZ : ∀ᶠ x in B.blurred,∀ i : Fin (D.n+1),X (i.val+1) (x,0)=view x := by
    filter_upwards [h₂,hv'] with x h₂ hv' i
    rw [hv',show φ x 0 = C.window y (incline B.Y x.2) from congrArg (C.window y) (he x),h₂]
  have hq : Tendsto (uncurry q) (T.points 0 (T.zone 0)) (𝓝 a₀) := by
    rw [←h.center]
    refine ((C.prj.continuous.tendsto _).comp ((hφ B').limit.mono_left hb)).congr' ?_
    exact .of_forall fun _ => C.window_left y _
  have hq' (x : Z) (z : ℂ) : AnalyticAt ℂ (q x) z := (radial_analytic ..).comp analyticAt_id.neg.cexp
  have hz₀ : ∀ᶠ x in B.blurred,T.Z 0 (x,0)=(G.W.Z (Fin.last D.n) x:ℂ) := by
    filter_upwards [h₂,h.first,h₃] with x hx hz ha
    rw [←hz,←hx]
    change Complex.exp (L.path (T.a x) (T.b x) 0 0) = Complex.exp (L.jointPath _ bg 0 _)
    rw [ha,L.jointPath_free L.zero_free (T.b x)]
    rfl
  have hz : ∀ᶠ x in B.blurred,Moving.surveyed W X V u (x,0)=normalized view V u x := by
    filter_upwards [hZ] with x hx
    have hj (i : Fin (D.n+1)) : W i (x,0)=(view x).1 i := by rw [hw,comp_apply,hx];rfl
    have h₀ : X (D.n+1) (x,0) = view x := hx (Fin.last D.n)
    rw [Moving.surveyed,Pi.mul_apply,comp_apply,h₀,products hj u]
    exact (div_eq_inv_mul _ _).symm
  have he' : ∀ᶠ x in T.points 0 (T.zone 0),(X 0 x).2=ρ (uncurry q x) := by
    rw [hx]
    exact .of_forall fun _ => rfl
  exact ⟨⟨S,fun _ => 0,.of_forall hd,.of_forall fun _ => le_rfl,uncurry q,hq,
    .of_forall (fun _ => hq' _ _),he',.of_forall he,hz₀,hz,ht' (hr.hol (h.states B') ha)⟩⟩

end AxisGeometry
end Hilbert16.Insertion.StateGraph


