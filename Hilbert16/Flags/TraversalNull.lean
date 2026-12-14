module

public import Hilbert16.Flags.Traversal

@[expose] public section

/-! A formally zero tree on a receding family vanishes at every
real nonnegative argument of almost every individual ray. -/

noncomputable section
open Function Filter Set Topology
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
theorem Traversal.null_ray (h : T.Traversal W X J D) (hz : D.Null J)
    (hh : ∀ᶠ x in T.points 0 (T.zone (Fin.last n)), AnalyticAt ℂ (sectionAt x.1 (D.root ∘ X (n+1))) x.2)
    (ht : ∀ᶠ b in m,AnalyticOnNhd ℝ (fun t : ℝ => D.root (X (n+1) (b,t))) (Ici 0)) :
    ∀ᶠ b in m,∀ t : ℝ,0 ≤ t → D.root (X (n+1) (b,t)) = 0 := by
  filter_upwards [h.selections,h.weights.fixed,T.fixed hh,h.travel.1.whole.fixed,ht] with b hp hw hh hg ht
  let R := journey X J D b
  have hv : R.band [] = sectionAt b (D.root ∘ X (n+1)) := by
    ext z
    exact congrFun (reads_journey X J D).root (b,z)
  have ha : ∀ w,R.array w = 0 := fun w => funext fun y => Tree.marked_eq_zero.mpr (hz _ _ y.2)
  have he : ∀ t : ℝ,0 ≤ t → R.band [] t = 0 := hp.zero hw trivial ha (hv.symm ▸ hh)
    (hv.symm ▸ hg.growth) (hv.symm ▸ ht)
  rw [hv] at he
  exact he

end Hilbert16.Flags.Layout.Moving
