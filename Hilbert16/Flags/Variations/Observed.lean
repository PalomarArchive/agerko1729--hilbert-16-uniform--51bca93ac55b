module

public import Hilbert16.Flags.Variations.BorderSight
public import Hilbert16.Flags.Variations.EnlargeBorder

@[expose] public section

/-! Observe both active inputs of a junction. A witness in
an individual test family supplies the uniform bounds. -/

noncomputable section
open Filter Function Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response TrialSegment Spectrum Implicit
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {side : Bool} {y : ι→ℝ}
local notation "Y" => (ι→ℂ)
local notation "X" => Point n (ι→ℂ)
local notation "ℬ" => L.sampleBorder y bg i side
variable {M A B C p : ℝ} {d : ℕ}
  {P : L.TargetFamily m B («Y»:=ι→ℂ)} {Q : β → Gaussian.Request ι d}
  [l.NeBot] (hc : L.FreezeContext M y bg)
attribute [local irreducible] sampleBorder
variable {j : Junction n (ι→ℂ)} {k : Fin (n+1)}
namespace Register
variable (R : L.Register bg y)

def upperSights (k : Fin (n+1)) : Set (L.Sight bg y k) :=
  {s | ∃ j ∈ R.edge k.val,∃ side, ∃ h : L.SingleBorder y bg k side (map j.before j.l),
    s = borderSight hc (.inl rfl) h.le}

def lowerSights (k : Fin (n+1)) : Set (L.Sight bg y k) :=
  {s | ∃ i : Fin (n+1),∃ j ∈ R.edge i.val,k.val+1=i.val ∧
    ∃ hk : k=prev i,∃ side,∃ h : L.SingleBorder y bg i side (map j.after j.l),
      s = borderSight hc (.inr hk) h.le}

def observed : L.Register bg y where
  active k := R.active k ∪ (R.upperSights hc k ∪ R.lowerSights hc k)
  edge := R.edge

theorem extra_observed : R.Fewer (R.observed hc) := ⟨fun _ _ h => .inl h,fun _ _ h => h⟩

theorem sees_upper (hj : j ∈ R.edge i.val) (h : L.SingleBorder y bg i side (map j.before j.l)) :
    borderSight hc (.inl rfl) h.le ∈ (R.observed hc).active i :=
  .inr (.inl ⟨j,hj,side,h,rfl⟩)

theorem sees_lower (hj : j ∈ R.edge i.val) (hk : k.val+1=i.val) (hk' : k=prev i)
    (h : L.SingleBorder y bg i side (map j.after j.l)) :
    borderSight hc (.inr hk') h.le ∈ (R.observed hc).active k :=
  .inr (.inr ⟨i,j,hj,hk,hk',side,h,rfl⟩)

variable {R} {R' : L.Register bg y}
theorem Fewer.observed (h : R.Fewer R') : (R.observed hc).Fewer (R'.observed hc) := by
  refine ⟨?_,h.2⟩
  rintro k s (hs|⟨j,hj,side,hb,rfl⟩|⟨i,j,hj,hk,hk',side,ha,rfl⟩)
  · exact .inl (h.1 k hs)
  · exact R'.sees_upper hc (h.2 _ hj) hb
  exact R'.sees_lower hc (h.2 _ hj) hk hk' ha

theorem Fewer.observed_first (h : R.Fewer (Register.first L A bg y)) :
    (R.observed hc).Fewer (Register.first L A bg y) := by
  refine ⟨?_,h.2⟩
  rintro k s (hs|⟨j,hj,side,hb,rfl⟩|⟨i,j,hj,hk,hk',side,ha,rfl⟩)
  · exact h.1 k hs
  · exact hb.first hc (.inl rfl) A
  exact ha.first hc (.inr hk') A

end Register
end Hilbert16.Flags.Layout

