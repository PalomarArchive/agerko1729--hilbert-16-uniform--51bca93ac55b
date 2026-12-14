module

public import Hilbert16.Flags.Segment.ScaleRegular

@[expose] public section

/-! The restored phases furnish all normalizing weights on
a moving family and on each sufficiently late fixed ray. -/

noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Moving
open TargetFamily Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β}
  {f : Frame α} {n d k : ℕ} {M B A p U C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β × ℂ → Gaussian.Request ι d} {i : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {drift : Option ℝ} {T : L.Moving m A B U p drift}
  {P X : L.TargetFamily (T.points 0 (T.zone i)) B (Y:=ι→ℂ)}
local notation "ℛ" => T.points 0 (T.zone i)

variable {g : β × ℂ → Point n (ι→ℂ)}

open Expansion
variable [l.NeBot] [m.NeBot]
    {X : Fin (n+1) → β × ℂ → Point n (ι→ℂ)}
    (hs : ∀ i,T.Restores bg i (X i)) (ht : ∀ i,T.Tracks i (X i))
    (hm : ∀ i,T.MasterTrial y bg i (X i)) (hc : L.FreezeContext M y bg) (hA : 0 < A)
include hs ht hm hc hA

theorem Restores.weights : T.Weights (fun i => coord i ∘ X i) := by
  have hr i := (hs i).scale_regular (hm i) hc (ht i) hA le_rfl
  have he i := (ht i).unit le_rfl
  refine ⟨fun i t ε hε => ((hr i).weighted (he i) t).restrict (T.core_zone i 0 hε),?_⟩
  filter_upwards [eventually_all.mpr fun i => (hm i).ray,
    eventually_all.mpr fun i => (hr i).rephase (he i)] with x hx hh
  exact ⟨fun i => (hx i).mono fun _ h => h i,hh⟩

end Hilbert16.Flags.Layout.Moving

