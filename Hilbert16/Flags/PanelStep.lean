module

public import Hilbert16.Flags.CentralField

@[expose] public section

/-! The lower ring is taken before substitution. Hence each
jump coefficient can be represented by the lower-level
induction hypothesis. Nonnegative first supports remain so
even when the lower coefficients have signed charges. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags
open Transfer Expansion Spectrum Exponent
variable {n q : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {D E : Tree n Y q} {J : Set Y}
local notation "X" => Point n Y
local notation "Ω" => X → ℂ

namespace Panels
variable (P Q : Panels n Y) (J K : Set Y) (q : ℕ)

def PositiveRow : {q : ℕ} → Tree n Y q → Prop
  | 0,_ => True
  | _+1,D => 0 ∈ lowerBounds D.support.set

def Transports : Prop := ∀ D : Tree n Y q,P.Fits J D → ∃ E : Tree n Y q,
  Q.Fits K E ∧ E.root = D.root ∧ (PositiveRow D → PositiveRow E) ∧
    (D.Clean → E.Clean ∧ E.centerValue = D.centerValue ∧ Central (fun _ => id) D E)

structure Interface where
  pivot : Tree n Y (q+1)
  regular : pivot.Clean
  fits : P.Fits J pivot
  array : Tree n Y (q+1) → ScalarArray Ω
  start : ∀ D,P.Fits J D → array D 0 0 = (D.next 0).root
  jets : ∀ D,P.Fits J D → ∀ t k,array D t k ∈ P.ring J q
  inverse : (array pivot 0 1)⁻¹ ∈ P.ring J q
  across : ∀ p ∈ Q.casesAt q,∃ (z : p.ι → X) (d : p.ι → ℂ),
      PivotExchange p.before z p.after p.large d pivot (array pivot) ∧
      ∀ D,P.Fits J D → Exchange p.before z p.after p.large d D (array D)

variable {P Q J K q}

theorem Transports.rings (h : P.Transports Q J K q) : P.ring J q ≤ Q.ring K q := by
  rintro f ⟨D,hD,rfl⟩
  obtain ⟨E,hE,he,_⟩ := h D hD
  exact ⟨E,hE,he⟩

theorem Transports.step (h : P.Transports Q J K q)
    (hk : K ⊆ J) (hu : P.fields (q+1) ≤ Q.fields (q+1)) (R : P.Interface Q J q) :
    P.Transports Q J K (q+1) := by
  intro D hD
  obtain ⟨d,hd,hr,_,hc⟩ := h _ (hD.next 0)
  obtain ⟨N,hN,hL,hT,hE,hx⟩ := assemble (P:=Q.Fits K) R.pivot D (P.ring J q)
    (R.jets _ R.fits) R.inverse (R.jets D hD) R.regular (R.fits.legal.restrict hk) (hD.legal.restrict hk)
    hd (hr.trans (R.start D hD).symm) (fun _ h => h.legal) Fits.zero (fun _ hm => h.rings hm)
  refine ⟨N,⟨hL,by rw [hN]; exact hu hD.root,?_,fun t => (hT t).checked⟩,hN,fun hh => (hE hh).2,?_⟩
  · intro p hp
    obtain ⟨z,e,hp,hv⟩ := R.across p hp
    exact hx hp (hv D hD)
  intro hv
  obtain ⟨hw,he⟩ := hE hv.1
  obtain ⟨hd,hf,hj⟩ := hc hv.2
  refine ⟨⟨he,hw.symm ▸ hd⟩,?_,hw.symm ▸ hr,hw.symm ▸ hj⟩
  change (N.next 0).centerValue = (D.next 0).centerValue
  rwa [hw]

theorem carry (hk : K ⊆ J) (hu : ∀ s ≤ q,P.fields s ≤ Q.fields s)
    (R : ∀ s < q,Nonempty (P.Interface Q J s)) : P.Transports Q J K q := by
  induction q with
  | zero =>
    exact fun D h => ⟨D,⟨h.legal.restrict hk,hu 0 le_rfl h.root⟩,rfl,id,fun hc => ⟨hc,rfl,trivial⟩⟩
  | succ q ih =>
    obtain ⟨r⟩ := R q (Nat.lt_succ_self q)
    exact (ih (fun s h => hu s (Nat.le_succ_of_le h)) (fun s h => R s (Nat.lt_succ_of_lt h))).step
      hk (hu _ le_rfl) r

end Panels

end Hilbert16.Flags
