module

public import Hilbert16.Flags.AxisAnalytic
public import Hilbert16.Flags.Intrinsic.ProfileAxis

@[expose] public section

/-! The restored real graph is contained in every earlier
graph. At each finite backstep this inclusion gives a
comparison of the full filters of axial inputs. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "R" => ℝ × (ι → ℝ)
local notation "E" => ℂ × (ι → ℂ)
local notation "Z" => (α × ℝ) × (ι → ℝ)
local notation "Ω" => SProd.sprod e (𝓝 y)
variable {l : Filter α} {B : ℝ} {n : ℕ} {f : Frame α} {L : Layout f l n}
open Layout Transfer
variable {bg : Fin (n+1)→(ι→ℂ)→ℂ} {P : Profile n ι} {D : Tree n (ι→ℂ) (n+1)}
    {a : β→α} {w : ℂ × (ι→ℂ)} {g : α → ℂ × (ι→ℂ)→ι→ℂ} {c : ℝ}


variable {P' : Profile n ι} {g' : α → ℂ × (ι→ℂ)→ι→ℂ} {M N : ℝ}

omit [Fintype ι] in
lemma axis_moves (L : Layout f l n) (bg : Fin (n+1)→Y→ℂ) (g : α→E→Y) (y : ι→ℝ) (B : ℝ) :
    Tendsto (axisPoint L bg g) (moving l B ×ˢ 𝓝 y) (axisFilter L bg g y) :=
  le_iSup (fun B => map (axisPoint L bg g) (moving l B ×ˢ 𝓝 y)) B

omit [Fintype ι] in
lemma axis_fixed (L : Layout f l n) (bg : Fin (n+1)→Y→ℂ) (g : α→E→Y) (y : ι→ℝ) :
    l.bind (fun a => map (axisPoint L bg g) (fixed a ×ˢ 𝓝 y)) ≤ axisFilter L bg g y := by
  intro S hS
  exact fixed_prod ((axis_moves L bg g y 0).eventually hS)

lemma State.real (h : State e y g v 0) :
    ∀ᶠ x in Ω,lift (retract (output g x).2) = (output g x).2 := by
  filter_upwards [eventually_all.mpr h.field] with x hx
  exact funext fun i => Complex.ext rfl (hx i).2.self_of_nhds.symm

theorem Retracts.axis_le (h : Retracts L bg P g)
    (hp : ∀ w,P'.solves (n+1) w → P.solves (n+1) w) (hg : ∀ B,Carrier L B y bg P' g' y) :
    axisFilter L bg g' y ≤ axisFilter L bg g y := by
  refine iSup_le fun B => ?_
  let w (x : Z) := (x.1,retract (output g' x).2)
  have hr : Continuous (retract (ι:=ι)) := by unfold retract;fun_prop
  have ht : Tendsto w (moving l B ×ˢ 𝓝 y) (moving l B ×ˢ 𝓝 y) :=
    tendsto_fst.prodMk (hr.continuousAt.tendsto.comp ((hg B).states 0).center)
  refine ((axis_moves L bg g y B).comp ht).congr' ?_
  filter_upwards [(hg B).charts,((hg B).states 0).real] with x hx hr
  have he : enter (parameter (w x))=output g' x := Prod.ext rfl hr
  have hs : P.solves (n+1) (L.jointPoint bg x.1.1 (enter (parameter (w x)))) := by
    rw [he];exact hp _ hx.here.2
  have hu : output g (w x)=output g' x := Prod.ext rfl ((h _ _ hs).trans hr)
  exact congrArg (L.jointPoint bg x.1.1) hu

theorem Readiness.axis_step (h : Readiness L bg y P g M)
    (hg : Readiness L bg y (P.step (lift v) D) g' N) :
    axisFilter L bg g' y ≤ axisFilter L bg g y :=
  (h.sectionAt 0).retracts.axis_le (P':=P.step (lift v) D) (fun _ hs => hs.1) hg.carrier

end Hilbert16.Flags.RealProfile

