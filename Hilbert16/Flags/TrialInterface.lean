module

public import Hilbert16.Flags.PanelTrial

@[expose] public section

/-! A single regular pivot and its ordinary trials provide
the two transition hypotheses for every old field. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags
open Transfer Expansion Spectrum Exponent
variable {n q : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {D E : Tree n Y q} {J : Set Y}
local notation "X" => Point n Y
local notation "Ω" => X → ℂ

open TrialSegment Implicit
namespace Panels
variable {P Q : Panels n Y} {v : ℕ → (Point n Y → ℂ) → Point n Y → ℂ}
    {u : (Y → ℂ) → Y → ℂ} {U : Tree n Y (q+1)}
def Trial.simple {p : Junction n Y} (a : P.Trial J q v p) (U : Tree n Y (q+1)) :=
  (∀ b,Rate p.l (Complex.re ∘ p.phase) b (U.root ∘ p.before)) ∧
  (∀ b,Rate p.l (Complex.re ∘ p.phase) b ((U.next 0).root ∘ p.after)) ∧
  ∃ c : ℂ,c ≠ 0 ∧ Tendsto (uncurry (fun i => v q (U.next 0).root ∘ a.path i)) (zone p.l) (𝓝 c)

variable {p : Junction n Y} (h : P.Differentiates J v u q) (a : P.Trial J q v p) (hU : P.Fits J U)
include h hU

theorem Trial.exchange : Exchange p.before (fun i => a.path i 1) p.after p.large a.distance U (jets v U) :=
  ⟨hU.checked.2.1 _ a.old,fun t => ⟨a.track h hU t⟩⟩

theorem Trial.pivot (he : a.simple U) :
    PivotExchange p.before (fun i => a.path i 1) p.after p.large a.distance U (jets v U) := by
  obtain ⟨hp,hz,c,hc,ht⟩ := he
  exact ⟨a.exchange h hU,hp,by rwa [jets_zero],a.track h hU 0,c,hc,ht⟩

theorem interface_of_trials (hc : U.Clean) (hi : (v q (U.next 0).root)⁻¹ ∈ P.ring J q)
    (ht : ∀ p ∈ Q.casesAt q,∃ a : P.Trial J q v p,a.simple U) :
    Nonempty (P.Interface Q J q) := by
  refine ⟨U,hc,hU,jets v,fun _ _ => jets_zero,fun _ hD => h.jets hD,by rwa [jets_one],?_⟩
  intro p hp
  obtain ⟨a,ha⟩ := ht p hp
  exact ⟨fun i => a.path i 1,a.distance,a.pivot h hU ha,fun _ hd => a.exchange h hd⟩
end Panels

end Hilbert16.Flags
