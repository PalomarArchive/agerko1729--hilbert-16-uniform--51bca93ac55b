module

public import Hilbert16.Flags.SeamTrial
public import Hilbert16.Flags.SeamBranch

@[expose] public section

/-! Horizontal jets of the real root and all inherited
components vanish along independent receding analytic arcs. -/

noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "R" => ℝ × (ι → ℝ)
local notation "E" => ℂ × (ι → ℂ)
local notation "Z" => (α × ℝ) × (ι → ℝ)
local notation "Ω" => SProd.sprod e (𝓝 y)
variable {a : β → α} {u : β→ℝ} {φ : β→ℂ→ι→ℂ} {N : ℕ} {F G : α → ℂ × (ι→ℂ) → ℂ}
local notation "z₀" => (ofReal ∘ u)
variable {c : ℝ} (hf : Pivot e y v F c) (hs : Senses e y v F N)
  (ha : Tendsto (fun x => (a x,u x)) m e) (h : Curves m u φ y N)

local notation "x₀" => testPoint a u φ
local notation "r" => readArc (root v F) a φ
local notation "t₀" => (scalar v F ∘ testPoint a u φ)
local notation "H₀" => (fun x => trial v (φ x) (F (a x)))


include hf ha h
lemma Pivot.agrees : ∀ᶠ x in m,r x (u x) = t₀ x := by
  filter_upwards [(h.reaches ha).eventually hf.branch.2.1,h.enter (a:=a)] with x hx he
  rw [readArc,comp_apply,←he]
  exact hx.1.value

lemma Pivot.at_root : ∀ᶠ x in m, along v (φ x) (u x,r x (u x)) = enter (parameter (RealProfile.forward v F (x₀ x))) := by
  filter_upwards [hf.agrees ha h,h.enter (a:=a)] with x hx he
  rw [RealProfile.forward,offset_parameter,enter_move,along,he,hx]
  rfl

lemma Pivot.zero_arc : ∀ᶠ x in m,read (H₀ x) (r x) =ᶠ[𝓝 (u x:ℂ)] 0 := by
  filter_upwards [(h.reaches ha).eventually hf.branch.2.1,h.enter (a:=a),h.regular] with x hx he hp
  have ht : Tendsto (arc (φ x)) (𝓝 (u x:ℂ)) (𝓝 (enter (parameter (x₀ x)))) := by
    rw [he]
    exact continuousAt_id.prodMk hp.1.continuousAt
  exact ht.eventually hx.1.zero

include hs
theorem Pivot.quiet : QuietThrough m z₀ r 0 N := by
  have ht := hf.branch.1.comp (h.reaches ha)
  refine QuietThrough.solve (hs.slow ha h ht (hf.agrees ha h))
    ((hf.realField.arcs h ha).mono fun _ hx => hx.1)
    (ofReal_ne_zero.mpr hf.unit) ?_ (hf.zero_arc ha h) ?_
  · have hz := hf.forward.comp (h.reaches ha)
    refine (hf.speed.comp hz).congr' ?_
    filter_upwards [hf.at_root ha h,hz.eventually hf.regular,h.regular] with x hx hv hp
    change Regular (F (a x)) (parameter (RealProfile.forward v F (x₀ x))) at hv
    change partialSlot v (F (a x)) _ = _
    have ha := hv.1
    rw [←hx] at ha
    exact ((trial_deriv hp.1 ha).trans (congrArg (partialSlot v (F (a x))) hx)).symm
  have hv := (continuous_ofReal.tendsto 0).comp ht
  rw [ofReal_zero] at hv
  exact hv.congr' ((hf.agrees ha h).mono fun _ hx => hx.symm)

omit ha h
theorem Pivot.observes : Observes e y (root v F) 0 N := fun ha h => hf.quiet hs ha h

theorem Pivot.observes_inherit {d : ℂ} (hg : Senses e y v G N)
    (hd : Tendsto (readField G) Ω (𝓝 d)) : Observes e y (inheritField v F G) d N := by
  intro β m a u φ ha h
  have ht := hf.branch.1.comp (h.reaches ha)
  refine (hf.quiet hs ha h).apply (hg.slow ha h ht (hf.agrees ha h)) ?_
  refine (hd.comp (hf.forward.comp (h.reaches ha))).congr' ?_
  exact (hf.at_root ha h).mono fun x hx => congrArg (G (a x)) hx.symm

end Hilbert16.Flags.RealProfile

