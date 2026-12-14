module

public import Hilbert16.Interior.SectorDisc

@[expose] public section

/-! # Joint Cauchy substitution of any finite list of parameters -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace Canvas
open Moving
variable {r i t : Fin (n+1)} (P : L.Canvas bg J) {V : Point n Y → ℂ}
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}

open Function Metric
variable {X : Type} {S : Set X} {q : ℕ} {hq : q ≤ n+1} {a : Filter (Point n Y)}
    [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] {W : Point n Y → ℂ} {g h : Y → ℂ}

namespace Disc
variable {I : Type} [Fintype I] [CompleteSpace Y] {P} (D : Disc I)
    {F : Point n (Y × (I → ℂ)) → ℂ} {φ : Y × (I → ℂ) → ℂ}
    {E : Point n Y → I → ℂ} {e : Y → I → ℂ}
    (ht : ∀ i,P.Track a (fun w => E w i) hq (fun y => e y i))
    (hg : MapsTo e J D.within)
    (hh : (P.over D.closed).Track (thicken a D.closed) F hq φ)
    (hf : ∀ᶠ w in a,w.2 ∈ J ∧ E w ∈ D.within ∧ AnalyticOnNhd ℂ (F ∘ attach w) D.closed)

def composeAt (s : Finset I) (F : Point n (Y × (I → ℂ)) → ℂ) (E : Point n Y → I → ℂ) (w : Point n (Y × (I → ℂ))) :=
  F (w.1,w.2.1,blend s (E (w.1,w.2.1)) w.2.2)
def centreAt (s : Finset I) (φ : Y × (I → ℂ) → ℂ) (e : Y → I → ℂ) (y : Y × (I → ℂ)) :=
  φ (y.1,blend s (e y.1) y.2)

include ht hg hh hf
theorem compose (s : Finset I) :
    (P.over D.closed).Track (thicken a D.closed) (composeAt s F E) hq (centreAt s φ e) := by
  induction s using Finset.induction with
  | empty =>
    have hb (u v : I → ℂ) : blend ∅ u v = v := by ext; simp [blend]
    rw [show composeAt ∅ F E = F by funext w; rw [composeAt,hb],
      show centreAt ∅ φ e = φ by funext y; rw [centreAt,hb]]
    exact hh
  | @insert i s _ ih =>
    let p := patch (Y:=Y) i
    let v := Prod.map (id : (Fin (n+1) → ℂ) → _) p
    let S := sphere (D.origin i) (D.radius i)
    have hm : MapsTo p ((J ×ˢ D.closed) ×ˢ closedBall (D.origin i) (D.radius i)) (J ×ˢ D.closed) :=
      fun _ h => ⟨h.1.1,D.updated i h.1.2 h.2⟩
    have hu := ih.pull (e:=p) (S:=(J ×ˢ D.closed) ×ˢ S) (fun _ _ => patch_hol i _)
      (fun _ hw => hm ⟨hw.1,sphere_subset_closedBall hw.2⟩) (D.patch_map i)
    have hv : ((P.over D.closed).over S).Track (thicken (thicken a D.closed) S)
        (composeAt s F E ∘ v) hq (centreAt s φ e ∘ p) := hu
    have hW : ∀ᶠ x in thicken a D.closed,x.2 ∈ J ×ˢ D.closed ∧
        E (x.1,x.2.1) i ∈ ball (D.origin i) (D.radius i) ∧
          AnalyticOnNhd ℂ ((composeAt s F E ∘ v) ∘ attach x) (closedBall (D.origin i) (D.radius i)) := by
      refine thicken_iff.mpr ?_
      filter_upwards [hf] with w hw y hy
      refine ⟨⟨hw.1,hy⟩,hw.2.1 i,fun z hz => ?_⟩
      have hζ := D.mixed s (D.incl hw.2.1) (D.updated i hy hz)
      change AnalyticAt ℂ (fun z => F (attach w (blend s (E w) (update y i z)))) z
      exact (hw.2.2 _ hζ).comp_of_eq (blend_hol s analyticAt_const (update_hol i analyticAt_const analyticAt_id)) rfl
    have hG := Track.assign (D.pos i) ((ht i).over D.closed) hv
      (fun w hw => (ih.analytic _ (hm hw)).comp (patch_hol i w)) (fun _ hw => hg hw.1 i) hW
    convert hG using 1 <;> funext w <;> simp [assign,p,v,patch,Prod.map,composeAt,centreAt,attach,blend_insert]

theorem substitute :
    P.Track a (fun w => F (attach w (E w))) hq (fun y => φ (y,e y)) := by
  let p := fun y : Y => (y,D.origin)
  have h := D.compose ht hg hh hf Finset.univ
  have hm : Tendsto (Prod.map id p) a (thicken a D.closed) :=
    tendsto_def.mpr fun _ h => (thicken_iff.mp h).mono fun _ hw => hw _ (D.incl D.centre)
  have hv := h.pull (S:=J) (e:=p) (fun _ _ => analyticAt_id.prod analyticAt_const)
    (fun _ hy => ⟨hy,D.incl D.centre⟩) hm
  have he (u v : I → ℂ) : blend Finset.univ u v = u := by ext; simp [blend]
  change P.Track a _ _ _ at hv
  convert hv using 1 <;> funext w <;> simp [p,composeAt,centreAt,attach,he]

end Disc
end Canvas
end Hilbert16.Flags.Layout
