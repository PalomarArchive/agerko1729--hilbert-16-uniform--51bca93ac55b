module

public import Hilbert16.Interior.LinkComplex
public import Hilbert16.Interior.LinkReindex
public import Hilbert16.Transfer.Layer.Model
public import Hilbert16.Transfer.Slow.Model

@[expose] public section

/-! # One-rate endpoint on a displaced real flag -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Links
open Elimination Insertion Flags Flags.Layout Flags.Complexify
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

def Signal (J : Set Y) (E : ℂ × Y → ℂ) :=
  ∀ {n : ℕ} {z : ℕ → Fin n → ℝ} {C : Flagged z} {f : C.box.Scalar} (H : Bridge.Clock C f),
  ∃ P : C.layout.Model (fun _ _ => 0) J, P.endpt = E ∧ P.r = H.r ∧ P.c = H.a ∧ P.ρ = H.a H.r

variable {J : Set Y} {E : ℂ × Y → ℂ}

theorem layer (D : Transfer.Layer.Data J) : Signal J D.endpt := by
  intro n z C f H
  exact ⟨D.model (H.support _ H.pos.ne') (fun i _ => H.support i) H.pos
    (a := fun _ => 0) analyticOnNhd_const (fun _ => analyticOnNhd_const),rfl,rfl,rfl,rfl⟩

theorem slow (D : Transfer.Slow.Data J) : Signal J D.endpt := by
  intro n z C f H
  exact ⟨D.model (H.support _ H.pos.ne') (fun i _ => H.support i) H.pos
    (a := fun _ => 0) analyticOnNhd_const (fun _ => analyticOnNhd_const),rfl,rfl,rfl,rfl⟩

variable {n : ℕ} {z : ℕ → Fin n → ℝ} {C : Flagged z} {f : C.box.Scalar} (H : Bridge.Clock C f)
    (v : X →L[ℝ] ℝ) {k : Ordinary C X → Y}

theorem Signal.strong (hs : Signal J E) (hk : AnalyticAt ℂ k (center C X))
    (hm : J ∈ 𝓝 (k (center C X))) :
    ∃ g, C.layout.UniformAction (center C X) (fun x => E (action H v x,k x.2)) g := by
  obtain ⟨P,he,hr,hc,hp⟩ := hs H
  let I := {y | AnalyticAt ℂ k y ∧ k y ∈ J}
  have hi : I ∈ 𝓝 (center C X) := hk.eventually_analyticAt.and (hk.continuousAt.eventually hm)
  let A := P.reindex (I := I) (fun i y _ => analytic_tags i y) (fun y _ => analytic_extra H v y)
    (fun _ h => h.1) (fun _ h => h.2)
  have hu : A.value = fun x => E (action H v x,k x.2) := by
    unfold Layout.Model.value Layout.Model.action Layout.Model.charge
    simp only [A,Layout.Model.reindex,he,hr,hc,hp,action]
  exact ⟨_,hu ▸ A.uniformAction hi⟩

end Hilbert16.Interior.Links
