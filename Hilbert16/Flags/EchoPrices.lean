module

public import Hilbert16.Flags.Zone.Compared
public import Hilbert16.Flags.Zone.LowerCost

@[expose] public section

/-! Transferring compensated weights between adjoining
samples and charging the defects of the lower row. -/

noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β Y : Type} {l : Filter α} {m e : Filter β} {f : Frame α} {n : ℕ}
  (L : Layout f l n) {B : ℝ} (i : Fin (n+1)) (a b : Point n Y)

def WeightCover : Prop :=
  ∀ j s,L.dep j → L.child j ≤ i → (∀ k ∈ s,k ≤ i) → compensated j s b ≤ 8*compensated j s a

variable {L i a b} {u t : ℝ}

lemma WeightCover.jet (h : L.WeightCover i a b) {j : Fin (n+1)} (hj : j ≤ i)
    (ht : 0 ≤ t) (ha : L.JetDamped j a t u) : L.JetDamped j b (t/8) u := by
  cases ha with
  | zero => exact .zero
  | cutoff k s hd ho hl hs hx =>
    have hh := h k s hd (hl.trans hj) (fun v hv => (hs v hv).trans hj)
    refine .cutoff k s hd ho hl hs (hx.trans (Real.exp_le_exp.mpr ?_))
    nlinarith only [mul_le_mul_of_nonneg_left hh ht]

namespace TargetFamily
variable (P Q : L.TargetFamily m B (Y:=Y))

def depthCost (i : Fin (n+1)) (x : β) := ‖(P.point x).1 i‖/P.speed i x

variable {P Q}

theorem TinyMove.covers (h : P.TinyMove Q e i) (S : P.CoordinateBudget e i) :
    ∀ᶠ x in e,L.WeightCover i (P.point x) (Q.point x) ∧ L.WeightCover i (Q.point x) (P.point x) := by
  have ht : ∀ᶠ x in e,∀ (j : Fin (n+1)) (s : Option (Fin (n+1))),L.dep j → L.child j ≤ i → (∀ k ∈ s,k ≤ i) →
      compensated j s (Q.point x) ≤ 8*compensated j s (P.point x) ∧ compensated j s (P.point x) ≤ 8*compensated j s (Q.point x) := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun s => ?_
    by_cases hj : L.dep j ∧ L.child j ≤ i ∧ (∀ k ∈ s,k ≤ i)
    · exact (h.weights S hj.1 hj.2.1 s hj.2.2).mono fun _ h _ _ _ => h
    exact .of_forall fun _ a b c => (hj ⟨a,b,c⟩).elim
  exact ht.mono fun _ h => ⟨fun j s hd hl hs => (h j s hd hl hs).1,fun j s hd hl hs => (h j s hd hl hs).2⟩

theorem EarlierCost.charge (h : P.EarlierCost e i) (hi : i ≠ 0) (ht : 0 < t) :
    ∃ s > (0:ℝ),∀ᶠ x in e,∀ v,L.JetDamped (prev i) (P.point x) t v → v ≤ Real.exp (-s*P.depthCost i x) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨t/C,div_pos ht hC,?_⟩
  filter_upwards [h] with x hx v hv
  cases hv with
  | zero => exact (Real.exp_pos _).le
  | cutoff j s hd ho hl hs hh =>
    have ho' : i ≤ j := by change i.val-1 < j.val at ho;change i.val ≤ j.val;omega
    have hV := hx _ _ ho' hd (hl.trans_lt (prev_lt hi)) (fun k hk => (hs k hk).trans_lt (prev_lt hi))
    refine hh.trans (Real.exp_le_exp.mpr ?_)
    have he := mul_le_mul_of_nonneg_left hV (div_pos ht hC).le
    rw [← mul_assoc,div_mul_cancel₀ _ hC.ne'] at he
    simpa only [depthCost,neg_mul] using neg_le_neg he

end TargetFamily
end Hilbert16.Flags.Layout

