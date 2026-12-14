module

public import Hilbert16.Interior.RibbonTrace

@[expose] public section

/-!
# Compatible Euler clocks for successive scalar preparations

Keep the former center among the candidates. A nearest
coordinate chosen on the physical points then gives a
chart on whole open base intervals. The clock ratio has
absolute value at most one.
-/

noncomputable section
open Set Filter
namespace Hilbert16.Interior.Scene
open Base Projection

variable {α ι : Type} [Fintype ι] {U : Generic α} {ε : ℝ}

theorem Generic.interval (U : Generic α) (I : α → Set ℝ) (h : ∀ p, (I p).OrdConnected)
    (hi : ∀ᶠ (z : Line α) in U.line, z.2 ∈ I z.1) : ∀ᶠ z in U.base, z.2 ∈ I z.1 := by
  let S := fun p => ({sInf (I p),sSup (I p)} : Finset ℝ)
  have hS (p) : (S p).card ≤ 2 := Finset.card_insert_le ..
  obtain ⟨J,hJ⟩ := Ribbon.gap U S hS
  have hp : ∀ᶠ (z : Line α) in U.line, J.area z.1 ⊆ I z.1 := by
    filter_upwards [J.physical,hi] with z hj hi
    exact fun x hx => (Projection.interval (h _) (J.connected _) (hJ _) _ hj _ hx).mp hi
  exact U.base_of (J.restrict (fun p => J.area p ⊆ I p) hp)
    (fun _ _ h => (Ribbon.of_restrict h).2 (Ribbon.of_restrict h).1)

theorem Generic.nearer (U : Generic α) (a b : α → ℝ)
    (h : ∀ᶠ (z : Line α) in U.line, |z.2-a z.1| ≤ |z.2-b z.1|) :
    ∀ᶠ z in U.base, |z.2-a z.1| ≤ |z.2-b z.1| := by
  let hs := Encoded.univ (α := α) (E := ℝ)
  have he := fun c : α → ℝ => ((Known.ident hs).sub (Known.parameter hs c)).abs
  have hv := U.promote ((he a).le (he b)).yes (h.mono fun _ h => ⟨mem_univ _,h⟩)
  exact hv.mono fun _ h => h.2

theorem Controlled.compatible {f : ι → ScalarAt α} (h : ∀ i, Controlled U (f i)) (old : α → ℝ)
    (he : 0 < ε) : ∃ A : Label α ι ε, ∀ᶠ z in U.base,
      z.2 ∈ A.region z.1 ∧ |z.2-A.center z.1| ≤ |z.2-old z.1| ∧ ∀ i, A.run z.1 z.2 i = f i z := by
  classical
  obtain ⟨I,_,hR⟩ := relations h
  obtain ⟨C,_,S,hS⟩ := hR.cover he
  let D := insert old C
  let T := ↥D × Bool × ↥S
  let key : T → Label α ι ε := fun t => ⟨t.1.val,t.2.1,t.2.2.val⟩
  have hn : ∀ᶠ (z : Line α) in U.line, ∀ c ∈ D, z.2 ≠ c z.1 :=
    (eventually_all_finset D).mpr fun c _ => U.coordinate c
  have ht : ∀ᶠ (z : Line α) in U.line, ∃ t, z.2 ∈ (key t).region z.1 ∧
      |z.2-(key t).center z.1| ≤ |z.2-old z.1| ∧ ∀ i, (key t).run z.1 z.2 i = f i z := by
    filter_upwards [hn,I.physical] with z hz hi
    obtain ⟨c,hc,hh⟩ := Finset.exists_min_image D (fun c => |z.2-c z.1|) ⟨old,Finset.mem_insert_self ..⟩
    obtain ⟨B,hB,hb,hz'⟩ := hS z.1 z.2 (c z.1) (fun i => f i z) ⟨hi,fun _ => rfl⟩ (hz _ hc)
      (fun _ h => hh _ (Finset.mem_insert_of_mem h))
    obtain ⟨d,hd⟩ := side_exists (hz _ hc)
    refine ⟨(⟨c,hc⟩,d,⟨B,hB⟩),⟨hd,?_⟩,hh _ (Finset.mem_insert_self ..),fun i => ?_⟩
    · change B.args z.1 (c z.1) (Base.side d (c z.1) z.2) ∈ _
      rw [side_abs hd]; exact hb
    change B.formula z.1 (c z.1) (Base.side d (c z.1) z.2) i = _
    rw [side_abs hd]
    exact (hz' i).symm
  obtain ⟨t,ht⟩ := Ultrafilter.eventually_exists_iff.mp ht
  let A := key t
  have hr := U.interval A.region (fun p => A.chart.connected_base _ _ _) (ht.mono fun _ h => h.1)
  have hc := U.nearer A.center old (ht.mono fun _ h => h.2.1)
  obtain ⟨J,hJ⟩ := U.ribbon hr
  have hb (i) : Trace U (fun z => A.run z.1 z.2 i) := ⟨J,(Known.ident J.encoded).run id A hJ i⟩
  exact ⟨A,hr.and (hc.and (eventually_all.mpr fun i => (hb i).lift_eq (h i).trace (ht.mono fun _ h => h.2.2 i)))⟩

end Hilbert16.Interior.Scene
