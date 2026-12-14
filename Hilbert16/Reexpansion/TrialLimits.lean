module

public import Hilbert16.Reexpansion.Range

@[expose] public section

/-!
# Numerical conclusions of the bounded and dominant trials

Only uncorrected slice values, local power bounds and a
visible reference width enter these comparisons.
-/

noncomputable section
open Filter Function Set Topology
namespace Hilbert16.Reexpansion.Family
open Elimination Box Box.Axis

variable {B D : Box} {F : B.Scalar} {A : B.Axis} {m : ℕ} {C : A.Contacts F m}
  (T : Family C D) (r : ℕ × D.Y → ℝ) (c : ℝ)

structure Trials : Prop where
  dim : D.dim ≤ B.dim
  fixed : T.Independent
  param : ∃ p, Sample D T.floor T.parameter p ∧ Tendsto p D.slices (𝓝 A.b)
  w : ∃ w, Sample D T.floor T.height w ∧ Tendsto w D.slices (𝓝 0)
  size : Sample D T.floor T.width r
  visible : (sliced D T.floor).Visible r
  zero : Tendsto r D.slices (𝓝 0)
  centre : ∃ h, Sample D T.floor T.mass h ∧
    Tendsto (fun t => h t / r t^(2*m.factorial)) D.slices (𝓝 c)

variable {T r c} {n : ℕ} {q : ℕ × ℕ → D.X × D.Y} {H : Correction D}
  {R : Calibrated C H.box}

structure Numerical (R : Calibrated C H.box) (c : ℝ) : Prop where
  range : R.Range
  small : Tendsto (R.width ∘ H.box.slice) D.slices (𝓝 0)
  mass : Tendsto (fun t => C.H (R.inputs t).1 / R.width (H.box.slice t)^(2*m.factorial))
    D.slices (𝓝 c)

theorem Numerical.hits (k : Numerical R c) :
    Tendsto (fun i => C.H (A.rest.atHit (R.σ i)) / R.width (H.box.atHit i)^(2*m.factorial))
      atTop (𝓝 c) := by
  refine (k.mass.comp (tendsto_id.prodMk H.box.hy)).congr' ?_
  filter_upwards [R.hit] with i hi
  change C.H (R.forward (H.box.atHit i)).1 / _ = _
  rw [hi]
  rfl

theorem Trials.numerical (h : T.Trials r c) (hq : T.L.Negligible (fun p => q p - T.init p)) :
    ∀ᶠ n in atTop, ∀ (H : Correction D) (R : Calibrated C H.box), T.Matches n q H R →
      Numerical R c := by
  obtain ⟨p,hp,hp'⟩ := h.param
  obtain ⟨w,hw,hw'⟩ := h.w
  obtain ⟨s,hs,hs'⟩ := h.centre
  filter_upwards [h.fixed.fixed hq,hp.lim hq hp',hw.lim hq hw',h.size.lim hq h.zero,
    hs.weighted h.size h.visible hq hs'] with n hf hp hw hz hm H R he
  have hb : H.box.slices = D.slices := rfl
  constructor
  · refine ⟨h.dim,hf H R he,?_,?_⟩
    · simp only [he.input,hb]
      exact hp
    · simp only [he.input,hb]
      exact hw
  · simp only [comp_def,he.2.2.2,he.point]
    exact hz
  · simp only [he.input,he.2.2.2,he.point]
    exact hm

theorem Trials.transverse {v : ℝ} {w : ℕ × D.Y → ℝ} (h : T.Trials r c)
    (hq : T.L.Negligible (fun p => q p - T.init p))
    (hs : Sample D T.floor T.height w) (hw : Tendsto (fun t => w t / r t) D.slices (𝓝 v)) :
    ∀ᶠ n in atTop, ∀ (H : Correction D) (R : Calibrated C H.box), T.Matches n q H R →
      Tendsto (fun t => (R.inputs t).2 / R.width (H.box.slice t)) D.slices (𝓝 v) := by
  have ht := hs.weighted h.size h.visible hq (k := 1) (by simpa only [pow_one] using hw)
  filter_upwards [ht] with n ht H R he
  simp only [he.input,he.2.2.2,he.point]
  simpa only [pow_one,height] using ht

abbrev rebase (E : D.Axis) (H : Correction D) : H.box.Axis := ⟨E.E,E.e,E.origin⟩

def before {E : D.Axis} (W : SectionWidth C E) (H : Correction D) : SectionWidth C (rebase E H) :=
  ⟨W.param,W.width,W.lower,W.upper,W.positive,W.large,W.small,W.mass⟩

theorem Trials.bounded {E : D.Axis} {W : SectionWidth C E} (h : T.Trials W.size c)
    (hq : T.L.Negligible (fun p => q p - T.init p)) (hn : Sample D T.floor T.numerator W.numerator) :
    ∀ᶠ n in atTop, ∀ (H : Correction D) (R : Calibrated C H.box), T.Matches n q H R →
      (before W H).Accurate R := by
  filter_upwards [h.size.relative hq h.visible,hn.divided hq h.visible m] with n hr he H R hc
  constructor
  · simp only [hc.2.2.2,hc.point]
    exact hr
  · simp only [Calibrated.project,comp_apply,hc.2.2.1,hc.point]
    exact he

end Hilbert16.Reexpansion.Family
