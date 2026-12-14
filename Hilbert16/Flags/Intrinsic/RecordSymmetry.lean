module

public import Hilbert16.Flags.Intrinsic.RecordControls
public import Hilbert16.Flags.Intrinsic.MirrorObserved

@[expose] public section

/-! On the seam the triangular state, and hence its complete
tuple of scale values and parameters, is real. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Profile.Columns
open Complexify
variable {ι : Type} {n : ℕ} {P : Profile n ι}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (C : P.Columns E)

private lemma star_lift {κ : Type} (v : κ→ℝ) : star (lift v)=lift v :=
  funext fun _ => Complex.conj_ofReal _

lemma star_inc (v : ComplexSpace E) : C.inc (star v) = star (C.inc v) := by
  have ha (x : Fin (Module.finrank ℝ E) → ℝ) : star (C.inc (lift x))=C.inc (lift x) := by
    obtain ⟨w,rfl⟩ := (realCoords E).surjective x
    change star (C.inc (incline E w))=C.inc (incline E w)
    rw [← C.real w,star_lift]
  have he : v=lift (Complex.re ∘ v)+Complex.I • lift (Complex.im ∘ v) := by
    funext i
    change v i = ((v i).re:ℂ) + Complex.I*((v i).im:ℂ)
    rw [mul_comm,Complex.re_add_im]
  rw [he,star_add,star_smul,star_lift,star_lift,map_add,map_smul,map_add,map_smul,star_add,star_smul,ha,ha]

lemma star_window (y : ι→ℝ) (v : ComplexSpace E) : C.window y (star v)=star (C.window y v) := by
  obtain ⟨w,hw⟩ := C.reality y
  have hh : star (C.prj (lift y))=C.prj (lift y) := by rw [hw]; exact star_lift (realCoords E w)
  rw [window,window,star_add,star_lift,← C.star_inc,star_sub,hh]

end Hilbert16.Flags.Layout.Profile.Columns

namespace Hilbert16.Flags.RealProfile
open Transfer Complexify Layout Layout.Deck
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ} {P : Profile n ι}
  {g : α → ℂ × (ι→ℂ) → ι→ℂ} {M : ℝ}
attribute [local irreducible] Moving.points sampleBorder
local notation "Y" => (ι→ℂ)
local notation "b" => P.ordinary L bg
local notation "G" => rawGate L bg y P g b
local notation "R" => rawTriple L bg y P g b

variable (h : Readiness L bg y P g M)
include h

lemma Readiness.axis_real : ∀ᶠ x in axisFilter L bg g y,star x=x := by
  refine eventually_iSup.mpr fun B => ?_
  change ∀ᶠ x in moving l B ×ˢ 𝓝 y,star (axisPoint L bg g x)=axisPoint L bg g x
  have hd := (h.carrier B).states 0
  filter_upwards [hd.center.eventually h.context.symm,eventually_all.mpr hd.field] with x hx hr
  have ht : star (output g x).2 = (output g x).2 := by
    funext j
    change star (g x.1.1 (enter (parameter x)) j)=_
    exact Complex.conj_eq_iff_im.mpr (hr j).2.self_of_nhds
  have he := L.joint_mirror bg x.1.1 (z:=(x.1.2:ℂ)) hx
  change L.jointPoint bg x.1.1 (star (x.1.2:ℂ),star (output g x).2) = star (axisPoint L bg g x) at he
  rw [ht,show star (x.1.2:ℂ)=(x.1.2:ℂ) from Complex.conj_ofReal _] at he
  exact he.symm

lemma Readiness.axis_star : Tendsto star (axisFilter L bg g y) (axisFilter L bg g y) :=
  tendsto_id.congr' (h.axis_real.mono fun _ hx => hx.symm)

end Hilbert16.Flags.RealProfile

namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α β ι : Type} [Fintype ι] {B : Box} {D : System α}
    {G : StateGraph D B} {m : Filter β} 
    {bg : Fin (D.n+1) → (ι→ℂ) → ℂ} {y : ι→ℝ} {P : Profile D.n ι}
    {g : α→ℂ × (ι→ℂ)→ι→ℂ} {C : P.Columns B.Y}
    {view : B.X × B.Y → Point D.n (ι→ℂ)} {s : Filter (Point D.n (ι→ℂ))}
    {V : Tree D.n (ι→ℂ) (D.n+1)} {f : B.Scalar} {u : Exponent (D.n+1)}
    {M : ℝ} {O : Set (ComplexSpace B.Y)} {t : PanelGate D.swell}
local notation "L" => D.wide
local notation "Y" => (ι→ℂ)
local notation "Z" => B.X × B.Y
local notation "a₀" => incline B.Y B.b
local notation "b" => P.ordinary L bg
local notation "ρ" => C.embed L bg y
local notation "J" => ρ '' O
local notation "G₀" => RealProfile.rawTriple L bg y P g b
local notation "F" => GateRegister.register (GateTriple.toGateRegister G₀) t
namespace Folio
variable (h : G.AxisGeometry D.wide bg y P g C view s)
  (hr : RealProfile.Readiness D.wide bg y P g M)
include h hr


theorem record_mirrored (hs : s=RealProfile.axisFilter L bg g y) : (record h hr).Mirrored := by
  subst s
  refine ⟨?_,(h.reaches.eventually hr.axis_real).filter_mono B.nearby_le_blurred,
    .of_forall fun t => Register.Mirrored.observed hr.context (hr.mirrored t) (RealProfile.rawTriple_linked t)⟩
  have ht := (C.window_analytic y a₀).continuousAt.tendsto
  rw [show C.window y a₀ = Complexify.lift y by rw [←h.center,C.window_center]] at ht
  filter_upwards [ht.eventually hr.symm] with x hx
  change b (C.window y (star x))=star (b (C.window y x))
  rw [C.star_window,hx]

end Folio
end Hilbert16.Insertion.StateGraph
