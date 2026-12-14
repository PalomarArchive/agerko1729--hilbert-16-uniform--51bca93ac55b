module

public import Hilbert16.Flags.JetLossGraph
public import Hilbert16.Flags.TrialCharts

@[expose] public section

/-! A common exponential scale for meromorphic growth
and the cutoff estimates on an active region. -/

noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.Layout
open Transfer CauchyGreen
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n N : ℕ} {L : Layout f l n}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y] [CompleteSpace Y]
  {z : β → Point n Y} {i : Fin (n+1)} {t : β → ℂ}
  {bg : Fin (n+1) → Y → ℂ} {F : Point n Y → ℂ} {S : RowFormula n Y}

def overhead (i : Fin (n+1)) (z : β → Point n Y) (t : β → ℂ) (x : β) := expense i (z x)+costHeight i (t x)

structure FreezeSite (L : Layout f l n) (m : Filter β) (bg : Fin (n+1) → Y → ℂ)
    (i : Fin (n+1)) (F : Point n Y → ℂ) (S : RowFormula n Y)
    (z : β → Point n Y) (t : β → ℂ) (N : ℕ) : Prop where
  large : Tendsto (expense i ∘ z) m atTop
  costs : ∀ r > 0,∀ C,∀ᶠ x in m,L.Compensation i (z x) r (jetPrice i (z x) (t x) C)
  samples : ∃ r > 0,∃ C,∀ᶠ x in m,L.FrozenAt bg i F S N r (jetPrice i (z x) (t x) C) (z x)

def frozenLoss (i : Fin (n+1)) (S : RowFormula n Y) (N : ℕ) (z : β → Point n Y) (x : β) :=
  jetSize N (S.live - S.frozen (z x)) (lowerPoint i (z x))

namespace FreezeSite
variable (h : L.FreezeSite m bg i F S z t N)
local notation "V" => overhead i z t
local notation "W" => frozenLoss i S N z
include h

omit [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] in
lemma late : Tendsto V m atTop := tendsto_atTop_mono (fun x => le_add_of_nonneg_right (costHeight_nonneg i (t x))) h.large

omit [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] in
lemma absorb {w : β → ℝ} (hw : ∀ᶠ x in m,0 ≤ w x)
    (he : ∃ D,∀ᶠ x in m,w x ≤ Real.exp (D*V x)*W x) :
    ∃ r > 0,∀ᶠ x in m,L.JetDamped i (z x) r (w x) := by
  obtain ⟨r,hr,C,hf⟩ := h.samples
  obtain ⟨D,hd⟩ := he
  refine ⟨_,half_pos hr,?_⟩
  filter_upwards [hf,h.costs _ (half_pos hr) D,hw,hd] with x hf hc hw hd
  refine hc.absorb hf.error hw ?_
  rw [jetPrice_mul hc.nonneg]
  exact hd

omit [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] in
lemma live : ExpJets m V N (fun _ => S.live) (lowerPoint i ∘ z) := by
  obtain ⟨r,hr,C,hf⟩ := h.samples
  refine ⟨hf.mono (fun _ h => h.smooth),fun k hk => ⟨C,?_⟩⟩
  filter_upwards [hf,h.costs _ hr C] with x hf hc
  have hg := hf.growth
  rw [jetPrice_mul hc.nonneg] at hg
  exact (le_jetSize hk _ _).trans hg

omit [CompleteSpace Y] in
lemma loss : JetLoss m V W N (fun a => S.live-S.frozen (z a)) (lowerPoint i ∘ z) := by
  obtain ⟨r,_,C,hf⟩ := h.samples
  refine ⟨hf.mono (fun _ h => h.smooth.sub h.hol.restrictScalars.contDiffAt),0,.of_forall fun a k hk => ?_⟩
  rw [zero_mul,Real.exp_zero,one_mul]
  exact le_jetSize hk _ _

end FreezeSite
end Hilbert16.Flags.Layout

