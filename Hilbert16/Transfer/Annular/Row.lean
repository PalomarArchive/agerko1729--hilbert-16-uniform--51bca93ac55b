module

public import Hilbert16.Transfer.Annular.Transfer

@[expose] public section

/-! Domains and growth of coefficient rows. At full depth
these are precisely the ordinary uniform band estimates. -/

noncomputable section

namespace Hilbert16.Flags.Layout.Moving

open Set Filter Topology Gluing

variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k t : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}

variable {H K r C : ℝ} {x : β × ℂ} {N : ℕ}

open CauchyGreen

structure RowRegular (i : Fin (n+1)) (G : β × ℂ → ℂ) : Prop where
  pole : T.PoleRegular i 0 (T.annulus i) G
  outer : i = Fin.last n → T.Growth i 0 (T.annulus i) G

variable {T}

lemma Regular.row_of (h : T.Regular i 0 (T.annulus i) G) : T.RowRegular i G :=
  ⟨h.pole,fun _ => h.growth⟩

lemma Regular.row (h : T.Regular i 0 (T.zone i) G) : T.RowRegular i G :=
  (h.restrict (T.annulus_zone i 0)).row_of

lemma PoleRegular.row (h : T.PoleRegular i 0 (T.annulus i) G) (hi : i ≠ Fin.last n) : T.RowRegular i G :=
  ⟨h,fun ht => (hi ht).elim⟩

lemma RowRegular.whole (h : T.RowRegular (Fin.last n) G) : T.Regular (Fin.last n) 0 (T.zone (Fin.last n)) G := by
  rw [← T.annulus_last]
  exact ⟨h.pole.smooth,h.outer rfl,h.pole.costs⟩

lemma RowRegular.zero : T.RowRegular i 0 := Regular.zero.row

lemma PoleRegular.of_hol (ha : ∀ᶠ x in T.points k O, AnalyticAt ℂ (sectionAt x.1 G) x.2)
    (hg : T.PoleGrowth i k O G) : T.PoleRegular i k O G :=
  ⟨ha.mono fun _ hz => hz.restrictScalars.contDiffAt,hg,Costs.zero (ha.mono fun _ hz => dbar_eq_zero hz.differentiableAt)⟩

variable [m.NeBot]

lemma RowRegular.add (hg : T.RowRegular i G) (hf : T.RowRegular i F) : T.RowRegular i (G+F) := by
  refine ⟨⟨?_,hg.pole.growth.add hf.pole.growth (T.annulus_zone i 0),(hg.pole.costs.add hf.pole.costs).congr ?_⟩,?_⟩
  · filter_upwards [hg.pole.smooth,hf.pole.smooth] with x hg hf using hg.add hf
  · filter_upwards [hg.pole.smooth,hf.pole.smooth] with x hg hf
    exact (dbar_add (hg.differentiableAt one_ne_zero) (hf.differentiableAt one_ne_zero)).symm
  exact fun hi => (hg.outer hi).add (hf.outer hi) (((T.re_large _ _).eventually_ge_atTop 0).filter_mono (T.annulus_zone _ _))

lemma RowRegular.mul (hg : T.RowRegular i G) (hf : T.RowRegular i F) : T.RowRegular i (G*F) := by
  refine ⟨⟨?_,hg.pole.growth.mul hf.pole.growth,
    ((hf.pole.costs.pole_mul hg.pole.growth).add (hg.pole.costs.pole_mul hf.pole.growth)).congr ?_⟩,?_⟩
  · filter_upwards [hg.pole.smooth,hf.pole.smooth] with x hg hf using hg.mul hf
  · filter_upwards [hg.pole.smooth,hf.pole.smooth] with x hg hf
    exact (dbar_mul (hg.differentiableAt one_ne_zero) (hf.differentiableAt one_ne_zero)).symm
  exact fun hi => (hf.outer hi).mul (hg.outer hi)

lemma RowRegular.sum {ι : Type*} {s : Finset ι} {g : ι → β × ℂ → ℂ}
    (h : ∀ j ∈ s, T.RowRegular i (g j)) : T.RowRegular i (∑ j ∈ s,g j) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih fun _ hi => h _ (Finset.mem_insert_of_mem hi))

end Hilbert16.Flags.Layout.Moving
