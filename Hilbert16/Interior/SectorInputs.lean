module

public import Hilbert16.Interior.SectorLower
public import Hilbert16.Interior.ContourMatch

@[expose] public section

/-! # The independent ordinary parameters of a separated transition -/

noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Action
open Elimination
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {n N : ℕ} {z : ℕ → Fin N → ℝ} {C : Flagged z}
    {q : (Fin N → ℝ) →L[ℝ] Point Q n} {p : Q} {b e r a : ℝ}
open Flags.Layout.Canvas
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X]
    (D : Transfer.RealForm Q X) (F : Contour.Journey (Contour.Input X n) X (Contour.Amps n))
    {U : Set (X × Contour.Amps n × ℂ × ℂ)} {A M : ℝ}
    {H : Additive.Input Q n × Dulac.Plane → ℝ} {V : ℝ → Point Q n → Prop}

abbrev Context (X : Type) (n : ℕ) := X × Contour.Amps n × ℂ × ℂ
def typed (n : ℕ) : Transfer.RealForm (Ordinary Q n) (Context X n) := D.prod ((Contour.amps n).prod plane)

omit [FiniteDimensional ℝ Q] in
lemma typed_zero (p : Q) : (typed D n).toC (p,0,0) = (D.toC p,0,0) := by
  change (D.toC p,(Contour.amps n).toC 0,plane.toC 0) = _
  simp

lemma typed_key (h : Hits C q p b e) : ∃ W : Key C q nearArgs (typed D n),dist W.value (p,0,0) ≤ e := by
  have hi : ∀ᶠ i in atTop, ‖nearArgs (hits C q i)‖ ≤ e + ‖((p,0,0) : Ordinary Q n)‖ :=
    h.mono fun _ h => (norm_le_norm_sub_add _ _).trans (add_le_add_left (by rw [← dist_eq_norm]; exact h.1) _)
  obtain ⟨W⟩ := Links.key C q nearArgs (typed D n) hi
  exact ⟨W,le_of_tendsto ((limit_hits C q W.limit).dist tendsto_const_nhds) (h.mono fun _ h => h.1)⟩

def Actions (a : ℝ) (U : Set (Context X n)) :=
  ∀ {α : Type} {l : Filter α} {f : Flags.Frame α} {m : ℕ} {L : Flags.Layout f l m}
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] [CompleteSpace Y]
    {bg : Fin (m+1) → Y → ℂ} {J : Set Y} {t : Fin (m+1)} {V : L.View bg J t} {D : Pivots L t}
    (G : Gauge D V) {ξ : Y → X × Contour.Amps n} {z : Y → ℂ} {y : Y},
    (D.t=0 → 2*a < D.u) → AnalyticOnNhd ℂ ξ J → AnalyticOnNhd ℂ z J →
    (∀ y∈J,((ξ y).1,(ξ y).2,G.delta y,z y)∈U) → J∈𝓝 y → ∃ g,L.UniformAction y (G.endpt (Gauge.run ξ z F)) g

theorem step_of_actions [CompleteSpace X] (h : Hits C q p b e) (hb : 0 < b) (ha : 2*a < b)
    (T : Bridge.Clock C (L ∘ q ∘ C.back)) (ht : Ahead T)
    (hu : ∀ y,dist y (p,0,0) ≤ e → (typed D n).toC y∈interior U)
    (hs : ∀ y∈U, ‖y.2.2.1‖ < Contour.width) (hF : Actions F a U)
    (hv : ∀ᶠ w in near C (Point Q n),F.finish (Contour.cast D (arg C q w)) = ↑(endpoint H (arg C q w))) :
    Step C q (endpoint H) := by
  obtain ⟨W,hW⟩ := typed_key D h
  let c := center C (Point Q n)
  let I := {y | AnalyticAt ℂ W.map y ∧ W.map y∈U}
  have h₀ : W.map c∈interior U := W.starts.symm ▸ hu _ hW
  have hI : I∈𝓝 c := W.hol.eventually_analyticAt.and
    (W.hol.continuousAt.eventually (mem_interior_iff_mem_nhds.mp h₀))
  let ξ := fun y => ((W.map y).1,(W.map y).2.1)
  let δ := fun y => (W.map y).2.2.1
  let z := fun y => (W.map y).2.2.2
  have h₁ y (hy : y∈I) : AnalyticAt ℂ ξ y :=
    (analyticAt_fst.comp hy.1).prod (analyticAt_fst.comp (analyticAt_snd.comp hy.1))
  have h₂ y (hy : y∈I) := analyticAt_snd.comp (analyticAt_snd.comp hy.1)
  obtain ⟨J,hJ,hJI,B,G,hb',hd,he⟩ := gauge T h hb ht hI (δ:=δ)
    (fun y hy => analyticAt_fst.comp (h₂ y hy)) (fun y hy => hs _ hy.2)
  obtain ⟨g,hg⟩ := hF G (ξ:=ξ) (z:=z) (fun he => ha.trans_le (hb' he))
    (fun y hy => h₁ _ (hJI hy)) (fun y hy => analyticAt_snd.comp (h₂ _ (hJI hy)))
    (fun y hy => by rw [hd]; exact (hJI hy).2) hJ
  refine ⟨_,g,hg,hv.mono fun w hw => ?_⟩
  change F.finish (G.input ξ (eval C w.1 w.2),z (eval C w.1 w.2).2) = _
  rw [← hw]
  unfold Gauge.input Gauge.site
  rw [hd,(he w).1,(he w).2]
  simp only [ξ,δ,z,W.same]; rfl

end Hilbert16.Interior.Links.Action
