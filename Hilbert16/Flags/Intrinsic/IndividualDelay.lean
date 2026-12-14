module

public import Hilbert16.Flags.RegisterVisit
public import Hilbert16.Flags.TraversalCenter

@[expose] public section

/-! An individual path advances only in the real direction.
A fixed delay does not change the induced sample filters. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.TestPath
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B V p : ℝ} {drift : Option ℝ}
  (T : L.TestPath a b A B V p drift) (i : Fin (n+1)) (k : ℕ) {δ : ℝ}

lemma individual_points (O : Set ℂ) :
    map Prod.snd (T.moving.points 0 (fun _ => O)) ≤ map Prod.snd (T.moving.points k (fun _ => O)) := by
  intro S hS
  change ∀ᶠ x in T.moving.points k (fun _ => O),x.2 ∈ S at hS
  obtain ⟨a,ha⟩ := (T.moving.every.mp hS).exists
  change ∀ᶠ x in T.moving.points 0 (fun _ => O),x.2 ∈ S
  refine T.moving.every.mpr ?_
  filter_upwards [eventually_ge_atTop (T.moving.stage k a)] with u hu z hz ht
  exact ha z hz (((hu.trans (le_max_right _ _)).trans (T.moving.stage_start _ _)).trans ht)

lemma individual_active :
    map Prod.snd (T.moving.points 0 (T.moving.active i δ)) ≤ map Prod.snd (T.moving.points k (T.moving.active i δ)) :=
  T.individual_points k (T.moving.active i δ 0)

lemma individual_narrow : map Prod.snd (T.moving.narrow i 0) ≤ map Prod.snd (T.moving.narrow i k) := by
  intro S hS
  change ∀ᶠ δ in 𝓝[>] (0:ℝ), S ∈ map Prod.snd (T.moving.points k (T.moving.collar i δ)) at hS
  exact hS.mono fun δ hs => T.individual_points k (T.moving.collar i δ 0) hs

lemma individual_flank : map Prod.snd (T.moving.narrow i 0) ≤ map Prod.snd (T.moving.flank i k) :=
  (T.individual_narrow i k).trans (map_mono (T.moving.narrow_flank _ _))

end Hilbert16.Flags.Layout.TestPath
