module

public import Hilbert16.Realization.Moving.Family

@[expose] public section

/-! Construct a moving family from controlled holomorphic paths.
Values of the index outside the eventual good set are immaterial. -/

noncomputable section

namespace Hilbert16.Flags.Layout

open Set Filter Topology

variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p M Y : ℝ}

theorem Ray.prepared [l.NeBot] [m.NeBot] {N : ℕ}
    (R : L.Ray m) (hu : ∀ x, -B < R.height x) (hg : ∀ᶠ x in m, ∃ D : L.TestPath (R.anchor x) (R.test x) A B U p, D.M = M ∧ D.N = N) :
    ∃ T : L.Moving m A B U p, T.M = M ∧ T.d = R.height ∧
      ∀ᶠ x in m, T.a x = R.anchor x ∧ T.b x = R.test x := by
  classical
  let good := fun x => ∃ D : L.TestPath (R.anchor x) (R.test x) A B U p, D.M = M ∧ D.N = N
  change ∀ᶠ x in m,good x at hg
  obtain ⟨t,ht⟩ := hg.exists
  let π := fun x => if good x then x else t
  have hπ : ∀ᶠ x in m, π x = x := hg.mono fun _ hx => ite_eq_left hx
  have hs (x) : good (π x) := by
    by_cases hx : good x
    · rwa [show π x = x from ite_eq_left hx]
    · rwa [show π x = t from ite_eq_right hx]
  choose D hM hN using hs
  let T : L.Moving m A B U p := {
    a := R.anchor ∘ π
    b := R.test ∘ π
    D := D
    M := M
    N := N
    common := fun x => ⟨hM x,hN x⟩
    d := R.height
    start := hu
    large := fun i => (R.grows i).1.congr' (hπ.mono fun x hx => by simp [Ray.F,hx])
    gaps := fun i j hj => ((R.grows i).2.1 _ hj).congr' (hπ.mono fun x hx => by simp [Ray.F,hx]) }
  exact ⟨T,rfl,rfl,hπ.mono fun _ hx => ⟨congrArg R.anchor hx,congrArg R.test hx⟩⟩

theorem Fixed.moving [l.NeBot] [m.NeBot] (H : L.Fixed M) (hA : M ≤ A) (hp : p ∈ Icc 2 U)
    (R : L.Ray m) (hu : ∀ x, -B < R.height x) (ha : Tendsto R.anchor m l) (hh : ∀ᶠ x in m, L.Holo (B+1) Y (R.test x)) :
    ∃ T : L.Moving m A B U p, T.M = M ∧ T.d = R.height ∧
      ∀ᶠ x in m, T.a x = R.anchor x ∧ T.b x = R.test x := by
  classical
  obtain ⟨N,hN⟩ := exists_nat_gt (U+1)
  refine R.prepared (N := N) hu ?_
  filter_upwards [ha.eventually (H.testPath_common hA B U Y hN),hh] with x hd hh using hd _ hh p hp

end Hilbert16.Flags.Layout
