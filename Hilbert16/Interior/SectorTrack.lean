module

public import Hilbert16.Interior.SectorPivotInner

@[expose] public section

/-! # Equality to a flag coefficient on a prescribed family of arguments -/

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

def attach (w : Point n Y) (t : X) : Point n (Y × X) := (w.1,w.2,t)
def thicken (a : Filter (Point n Y)) (S : Set X) := Filter.map (uncurry attach) (a ×ˢ 𝓟 S)

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] in
lemma thicken_iff {p : Point n (Y × X) → Prop} :
    (∀ᶠ w in thicken a S,p w) ↔ ∀ᶠ w in a, ∀ x ∈ S,p (attach w x) := by
  rw [thicken,eventually_map,eventually_prod_iff]
  constructor
  · rintro ⟨u,hu,v,hv,h⟩
    exact hu.mono fun w hw x hx => h hw (hv hx)
  intro h
  exact ⟨_,h,(· ∈ S),eventually_principal.mpr fun _ h => h,by intro w hw x hx; exact hw x hx⟩

def Track (a : Filter (Point n Y)) (V : Point n Y → ℂ) (hq : q ≤ n+1) (g : Y → ℂ) :=
  ∃ W,P.Normal W hq g ∧ W =ᶠ[a] V

variable {P}
omit [IsScalarTower ℝ ℂ Y] in
lemma Normal.track (hv : P.Normal V hq g) : P.Track a V hq g := ⟨V,hv,.rfl⟩

namespace Track
variable (hv : P.Track a V hq g)
include hv
omit [IsScalarTower ℝ ℂ Y] in
lemma analytic : AnalyticOnNhd ℂ g J := Normal.analytic hv.choose_spec.1

omit [IsScalarTower ℝ ℂ Y] in
lemma congr (he : V =ᶠ[a] W) : P.Track a W hq g :=
  ⟨_,hv.choose_spec.1,hv.choose_spec.2.trans he⟩

omit [IsScalarTower ℝ ℂ Y] in
lemma mono {a' : Filter (Point n Y)} (ha : a' ≤ a) : P.Track a' V hq g :=
  ⟨_,hv.choose_spec.1,hv.choose_spec.2.filter_mono ha⟩

lemma change (ha : ∀ᶠ w in a,w.2 ∈ J) (hh : AnalyticOnNhd ℂ h J) (he : EqOn g h J) : P.Track a V hq h := by
  obtain ⟨_,hw,hh'⟩ := hv
  refine ⟨_,hw.adjust hh,?_⟩
  filter_upwards [ha,hh'] with w hw hv
  simp only [hv,he hw,sub_self,add_zero]

omit [IsScalarTower ℝ ℂ Y] in
lemma combine (hw : P.Track a W hq h) {F : ℂ × ℂ → ℂ} (hf : ∀ y∈J,AnalyticAt ℂ F (g y,h y)) :
    P.Track a (fun w => F (V w,W w)) hq (fun y => F (g y,h y)) := by
  refine ⟨_,Normal.combine hv.choose_spec.1 hw.choose_spec.1 hf,?_⟩
  filter_upwards [hv.choose_spec.2,hw.choose_spec.2] with x hx hy
  rw [hx,hy]

omit [IsScalarTower ℝ ℂ Y] in
lemma mul (hw : P.Track a W hq h) : P.Track a (V*W) hq (g*h) :=
  hv.combine hw (F:=fun x => x.1*x.2) fun _ _ => analyticAt_fst.mul analyticAt_snd

omit [IsScalarTower ℝ ℂ Y] in
lemma add (hw : P.Track a W hq h) : P.Track a (V+W) hq (g+h) :=
  hv.combine hw (F:=fun x => x.1+x.2) fun _ _ => analyticAt_fst.add analyticAt_snd

omit [IsScalarTower ℝ ℂ Y] in
lemma map {F : ℂ → ℂ} (hf : ∀ y∈J,AnalyticAt ℂ F (g y)) : P.Track a (F ∘ V) hq (F ∘ g) :=
  hv.combine hv (F:=F ∘ Prod.fst) fun y hy => (hf y hy).comp_of_eq analyticAt_fst rfl

variable [CompleteSpace Y] [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X]
lemma over (S : Set X) : (P.over S).Track (thicken a S) (V ∘ Prod.map id Prod.fst) hq (g ∘ Prod.fst) :=
  ⟨_,hv.choose_spec.1.over S, thicken_iff.mpr (hv.choose_spec.2.mono fun _ h _ _ => h)⟩

end Track
end Canvas
end Hilbert16.Flags.Layout
