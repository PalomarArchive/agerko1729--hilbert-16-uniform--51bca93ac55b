module

public import Hilbert16.Flags.JointExtend
public import Hilbert16.Flags.JointGaps
public import Hilbert16.Flags.Variations.RestoredData

@[expose] public section

/-! At each fixed backstep and side exponent, the accuracy and
transition estimates can be recovered at all large buffers. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Deck
open Transfer Complexify Profile
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ} {M : ℝ}
  {P : Profile n ι} {D : Tree n (ι→ℂ) (n+1)} {v : ι→ℂ} {F : (ι→ℂ)→L[ℂ] ℂ}
local notation "Y" => (ι → ℂ)

def Prepared (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) (y : ι→ℝ) :=
  ∀ B p : ℝ,2 ≤ p → ∀ᶠ A in atTop,PreparedAt P L bg y B A p

def PivotPrepared (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ)
    (y : ι→ℝ) (v : Y) (D : Tree n Y (n+1)) :=
  ∀ B p : ℝ,2 ≤ p → ∀ᶠ A in atTop,P.Revisits L bg y A p v D (fun _ => B) ∧
    P.Residual L bg y A p v D (fun _ => B) ∧ P.PivotGaps L bg y A p D (fun _ => B)

variable [l.NeBot] (hc : L.FreezeContext M y bg)
include hc

theorem Prepared.empty : Prepared Profile.empty L bg y :=
  fun _ _ hp => (eventually_ge_atTop M).mono fun _ hA => prepared_empty hc hA hp

theorem Prepared.step (h : Prepared P L bg y) (hv : PivotPrepared P L bg y v D)
    (hF : ∀ w ∈ (P.step v D).offsets,w-F w • v ∈ P.offsets) :
    Prepared (P.step v D) L bg y := by
  intro B p hp
  have hq : 2 ≤ p+1 := by linarith
  filter_upwards [eventually_ge_atTop (0:ℝ),h B p hp,h B (p+1) hq,hv B p hp,hv B (p+1) hq]
    with A hA hr hr' hv hv'
  obtain ⟨r,hr,_,_⟩ := hr
  obtain ⟨t,ht,_,hh⟩ := hr'
  obtain ⟨s,hs⟩ := Restorable.extend hc.analytic hc.symm hr ht hv'.1 hv.1 hv.2.1 hA hp
  have hm := Restorable.moves hc.analytic hc.symm hF hs ht hv'.1 hA hp
  exact ⟨s,hs,hm.guards,Gaps.extend hc.analytic hc.symm hm hh hv'.2.2 hA hp⟩

theorem Prepared.data (h : Prepared P L bg y) (hP : P.Reflects y) (B p : ℝ) (hp : 2 ≤ p)
    (N : ℕ) (hN : p ≤ (N:ℝ)) :
    ∀ᶠ A in atTop,∀ᶠ d : ℕ in atTop,∀ᶠ k : ℕ in atTop,
      ∀ {β : Type} {m : Filter β} {φ ψ : β → ℂ → Y}
        {a : β → α} (ha : Tendsto a m l),SolvedTrace P L bg a m (B+2) y φ ψ →
        (restored P L bg a ha d k φ ψ).Data bg y M A B p d N := by
  have hq : 2 ≤ p+2 := by linarith
  filter_upwards [eventually_ge_atTop M,h B _ hq,h (B+1) _ hq,h (B+1+1) _ hq] with A ha h₀ h₁ h₂
  obtain ⟨m,hm⟩ := exists_nat_gt (p+5)
  filter_upwards [eventually_ge_atTop m,eventually_gt_atTop (13+(N+3)*2)] with d hd hd'
  have hr := hm.le.trans (Nat.cast_le.mpr hd)
  obtain ⟨r,_,hr⟩ := restoredDataAt hc ha hp hN hr hd' (by linarith) h₀ h₁ h₂ hP
  exact (eventually_ge_atTop r).mono hr

end Hilbert16.Flags.Layout.Deck
