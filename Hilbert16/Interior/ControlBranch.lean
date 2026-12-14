module

public import Hilbert16.Interior.RibbonLaw

@[expose] public section

/-! # Simultaneous chart selection on open base intervals -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Base

variable {α ι : Type} [Fintype ι] {U : Generic α} {ε : ℝ}

theorem track {R : α → ℝ → (ι → ℂ) → Prop} {L : Library α ι ε} {z : Line α → ι → ℂ}
    (h : L.covers R) (he : ε ≤ 1)
    (ha : ∀ᶠ p in U.base, AnalyticAt ℝ (fun t => z (p.1,t)) p.2)
    (hr : ∀ᶠ p in U.base, R p.1 p.2 (z p)) :
    ∃ i, ∀ᶠ p in U.base, p.2 ∈ (L.label i).region p.1 ∧ (L.label i).run p.1 p.2 = z p := by
  obtain ⟨I,hI⟩ := U.ribbon ((U.avoiding L.cuts L.card).and (ha.and hr))
  let fits := fun i a => ∀ x ∈ I.area a, x ∈ (L.label i).region a ∧ (L.label i).run a x = z (a,x)
  have hh : ∀ᶠ (p : Line α) in U.line, ∃ i, fits i p.1 := by
    filter_upwards [I.physical] with p hp
    obtain ⟨i,hi,hz⟩ := Library.tracks he h (I.open' p.1) (I.connected p.1) ⟨_,hp⟩
      (fun _ h => (hI _ _ h).1) (fun _ h => (hI _ _ h).2.1) (fun _ h => (hI _ _ h).2.2)
    exact ⟨i,fun _ h => ⟨hi h,hz h⟩⟩
  obtain ⟨i,hi⟩ := Ultrafilter.eventually_exists_iff.mp hh
  exact ⟨i,U.base_of (I.restrict _ hi) fun p x hx =>
    (Ribbon.of_restrict hx).2 x (Ribbon.of_restrict hx).1⟩

namespace Controlled

theorem prepare {f : ι → ScalarAt α} (h : ∀ i, Controlled U (f i)) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ A : Label α ι ε, ∀ᶠ p in U.base, p.2 ∈ A.region p.1 ∧ ∀ i, A.run p.1 p.2 i = f i p := by
  obtain ⟨I,ha,hR⟩ := relations h
  obtain ⟨L,hL⟩ := (hR.cover he).library
  let z := fun p i => f i p
  obtain ⟨i,hi⟩ := track (U := U) (z := z) hL he' (U.base_of I (fun _ _ h => ha _ _ h))
    (U.base_of I (fun _ _ h => ⟨h,fun _ => rfl⟩))
  exact ⟨L.label i,hi.mono fun _ h => ⟨h.1,congrFun h.2⟩⟩

variable {f g : ScalarAt α}

theorem zero_or (h : Controlled U f) :
    (∀ᶠ z in U.base, f z = 0) ∨ ∀ᶠ z in U.base, f z ≠ 0 := by
  obtain ⟨A,ha⟩ := prepare (fun _ : Unit => h) zero_lt_one le_rfl
  let b := fun p => (A.chart.lead ()).coefficient p (A.center p)
  have he : ∀ᶠ z in U.base, f z = 0 ↔ b z.1 = 0 := by
    filter_upwards [ha] with p hp
    rw [← hp.2 ()]
    exact A.chart.branch_zero _ _ le_rfl _ hp.1 ()
  by_cases hh : ∀ᶠ (z : Line α) in U.line, b z.1 = 0
  · exact Or.inl ((he.and (U.parameter (q := fun a => b a = 0) hh)).mono fun _ h => h.1.mpr h.2)
  exact Or.inr ((he.and (U.parameter (q := fun a => b a ≠ 0) (Ultrafilter.eventually_not.mpr hh))).mono
    fun _ h => h.1.not.mpr h.2)

theorem lift_zero (h : Controlled U f) (he : ∀ᶠ z in U.line, f z = 0) : ∀ᶠ z in U.base, f z = 0 := by
  rcases h.zero_or with h|h
  · exact h
  obtain ⟨_,he,h⟩ := (he.and (h.filter_mono U.line_le)).exists
  exact (h he).elim

theorem lift_ne (h : Controlled U f) (he : ∀ᶠ z in U.line, f z ≠ 0) : ∀ᶠ z in U.base, f z ≠ 0 := by
  rcases h.zero_or with h|h
  · obtain ⟨_,he,h⟩ := (he.and (h.filter_mono U.line_le)).exists
    exact (he h).elim
  exact h

theorem inv (h : Controlled U f) : Controlled U f⁻¹ := by
  rcases h.zero_or with h₀|h₀
  · exact (const U 0).congr (h₀.mono fun _ h => by simp [h])
  obtain ⟨s,hs,hh⟩ := h.algebraic
  exact ⟨(h.analytic.and h₀).mono fun _ h => h.1.inv h.2,s,hs,fun {_} F he => inv_mem (hh F he)⟩

theorem div (h : Controlled U f) (k : Controlled U g) : Controlled U (f/g) := by
  simpa only [div_eq_mul_inv] using h.mul k.inv

theorem absPower (h : Controlled U f) (q : ℚ) : Controlled U (fun z => power q (f z)) := by
  rcases h.zero_or with h₀|h₀
  · exact (const U (power q 0)).congr (h₀.mono fun _ h => congrArg (power q) h.symm)
  obtain ⟨s,hs,hh⟩ := h.algebraic
  exact ⟨(h.analytic.and h₀).mono fun _ h => (analytic_power q h.2).comp_of_eq h.1 rfl,
    s,hs,fun {_} F he => absPower_mem (hh F he) q⟩

end Controlled
end Hilbert16.Interior.Scene
