module

public import Mathlib.Analysis.Complex.Conformal
public import Hilbert16.Flags.TraversalNull
public import Hilbert16.Flags.DirectionalTracks

@[expose] public section

/-! On the highest band the list of admissible defects is empty.
Complex differentiability on this closed zone suffices for the
maximum argument in its interior. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.TestPath
open Expansion Gluing
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  {D : L.TestPath a b A B U p drift} {i : Fin (n+1)} {ε : ℝ}
  {Y : Type} [Zero Y] {R : Bands Y} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}


open Complex CauchyGreen
lemma Regular.differentiable_last {O : Set ℂ} {G : ℂ → ℂ} (h : D.Regular (Fin.last n) O G) :
    ∀ᶠ z in far O,DifferentiableAt ℂ G z := by
  obtain ⟨ε,_,S,hs,c,_,hh⟩ := h.defects
  filter_upwards [hs,hh,h.smooth] with z hs hh hd
  have he : Gluing.envelope S c z = 0 := Finset.sum_eq_zero fun q hq => by
    have hn : z ∉ q.support := fun hv => (hs q hq hv).last
    simp [Term.bound,hn]
  rw [he,norm_le_zero_iff] at hh
  apply differentiableAt_complex_iff_differentiableAt_real.mpr
  refine ⟨hd.differentiableAt one_ne_zero,?_⟩
  rw [TrialSegment.direction_eq G z Complex.I,hh,mul_zero,add_zero,smul_eq_mul]

variable (D) (W : Fin (n+1) → ℂ → ℂ) (R)

variable {D W R} (h : D.Selections W R) (hW : D.Weights W)
include h hW

theorem Selections.zero_regular (hv : R.admissible []) (hz : ∀ w,R.array w = 0)
    (hg : D.Regular (Fin.last n) (D.zone (Fin.last n)) (R.band []))
    (hr : AnalyticOnNhd ℝ (fun x : ℝ => R.band [] x) (Ici 0)) :
    ∀ u : ℝ,0 ≤ u → R.band [] u = 0 := by
  obtain ⟨S,X,hS,hhol,hq,hp,hu,hX,hfront,hin⟩ := D.root_setting_smooth (hg.smooth.and hg.differentiable_last) hg.growth
  let H := D.root R hv hg
  have hf : Maximum.FlatRay S.G (D.scale (Fin.last n)) := by
    rw [hS]
    exact h.flat hW H hz
  have he := S.root_zero hhol hq hp hf
    (hu.mono fun _ hu => hu.2.trans (add_le_add_right ((D.band _).δ_small.trans (by norm_num)) _)) hX hfront hin
  have ht : ∀ᶠ u : ℝ in atTop, R.band [] u = 0 := hu.mono fun _ hu => (congrFun hS _).symm.trans (he hu.1)
  exact fun _ hu => Continuation.zero_on_interval isPreconnected_Ici (eventually_ge_atTop 0) hr ht hu


end Hilbert16.Flags.Layout.TestPath
namespace Hilbert16.Flags.Layout.Moving
open Expansion Gluing Transfer
variable {α : Type*} {β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k d : ℕ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
  {q : ℕ} {Y : Type} {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
  (W : Fin (n+1) → β × ℂ → ℂ) (X : ℕ → β × ℂ → Point n Y)
  {V : Point n Y → ℂ} {S : Support} {H : ℝ → Tree n Y q} {D : Tree n Y (n+1)}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {g : Bool → Y → ℂ} {u : Exponent (n+1)} {c : Bool → ℂ}



variable {T W X}
theorem Traversal.null_real (h : T.Traversal W X J D) (hz : D.Null J)
    (ht : ∀ᶠ b in m,AnalyticOnNhd ℝ (fun t : ℝ => D.root (X (n+1) (b,t))) (Ici 0)) :
    ∀ᶠ b in m,∀ t : ℝ,0 ≤ t → D.root (X (n+1) (b,t)) = 0 := by
  filter_upwards [h.selections,h.weights.fixed,h.travel.1.whole.fixed,ht] with b hp hw hg ht
  let R := journey X J D b
  have hv : R.band [] = sectionAt b (D.root ∘ X (n+1)) := by
    ext z
    exact congrFun (reads_journey X J D).root (b,z)
  have ha : ∀ w,R.array w = 0 := fun w => funext fun y => Tree.marked_eq_zero.mpr (hz _ _ y.2)
  have he : ∀ t : ℝ,0 ≤ t → R.band [] t = 0 := hp.zero_regular hw trivial ha
    (hv.symm ▸ hg) (hv.symm ▸ ht)
  rw [hv] at he
  exact he

end Hilbert16.Flags.Layout.Moving



