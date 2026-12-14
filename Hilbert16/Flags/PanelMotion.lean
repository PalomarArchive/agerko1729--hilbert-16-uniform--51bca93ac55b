module

public import Hilbert16.Flags.Perturb
public import Hilbert16.Flags.CentralField

@[expose] public section

/-! An intrinsic differential acting on the collected
representations at all levels. The central row is
differentiated without any contribution from the weight. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags
open Transfer Expansion Spectrum Exponent
variable {n q : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {D E : Tree n Y q} {J : Set Y}
local notation "X" => Point n Y
local notation "Ω" => X → ℂ

namespace Panels
variable (P : Panels n Y) (J : Set Y) (v : ℕ → (Point n Y → ℂ) → Point n Y → ℂ)
    (u : (Y → ℂ) → Y → ℂ)

def Differentiates (q : ℕ) := ∀ D : Tree n Y q,P.Fits J D → ∃ E : Tree n Y q,
  P.Fits J E ∧ E.root = v q D.root ∧ (D.Clean → E.Clean ∧ E.centerValue = u D.centerValue ∧ Central v D E)

structure Variations (q : ℕ) where
  speed : Tree n Y (q+1)
  regular : 0 ∈ lowerBounds speed.support.set
  fits : P.Fits J speed
  zero : v q 0 = 0
  stable : ∀ f ∈ P.ring J (q+1),v (q+1) f ∈ P.fields (q+1)
  varies : ∀ p ∈ P.casesAt q,∀ D : Tree n Y (q+1),P.Fits J D → ∃ b,∀ᶠ a in atTop,
    Nonempty (Perturb p.large p.before p.after D speed (v (q+1) D.root)
      (fun t => v q (D.next t).root) b a)

variable {P J v u}

theorem Differentiates.ring (h : P.Differentiates J v u q) {f : Point n Y → ℂ}
    (hf : f ∈ P.ring J q) : v q f ∈ P.ring J q := by
  obtain ⟨D,hD,rfl⟩ := hf
  obtain ⟨E,hE,he,_⟩ := h D hD
  exact ⟨E,hE,he⟩

theorem Differentiates.step (h : P.Differentiates J v u q) (R : P.Variations J v q) :
    P.Differentiates J v u (q+1) := by
  intro D hD
  obtain ⟨d,hd,hr,hc⟩ := h _ (hD.next 0)
  have he (t) (ht : t ∉ D.support.set) : v q (D.next t).root = 0 := by
    rw [hD.legal.unroll.1 t ht,Tree.zero_root,R.zero]
  have hx (p) (hp : p ∈ P.casesAt q) := perturbed_transition (hD.checked.2.1 p hp)
    (R.varies p hp D hD).choose_spec
  obtain ⟨N,hN,hf,hn⟩ := hD.derivative R.fits R.regular (R.stable _ hD.mem)
    (fun t => h.ring (hD.next t).mem) he hd hr hx
  refine ⟨N,hN,hf,fun hv => ?_⟩
  obtain ⟨hw,ht⟩ := hn hv.1
  obtain ⟨ha,hb,hj⟩ := hc hv.2
  refine ⟨⟨hw,ht.symm ▸ ha⟩,?_,ht.symm ▸ hr,ht.symm ▸ hj⟩
  change (N.next 0).centerValue = u (D.next 0).centerValue
  rwa [ht]

theorem differentiate (h : P.Differentiates J v u 0)
    (R : ∀ s < q,Nonempty (P.Variations J v s)) : P.Differentiates J v u q := by
  induction q with
  | zero => exact h
  | succ q ih =>
    obtain ⟨r⟩ := R q (Nat.lt_succ_self q)
    exact (ih (fun s h => R s (Nat.lt_succ_of_lt h))).step r

end Panels

end Hilbert16.Flags
