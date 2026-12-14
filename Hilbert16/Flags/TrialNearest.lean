module

public import Hilbert16.Flags.NearestSmooth
public import Hilbert16.Flags.ReadFrozen
public import Hilbert16.Flags.TrialJets

@[expose] public section

/-! The transverse displacement is determined by the
field on the balanced locus. The nearest branch is a
smooth germ in all independent inputs. -/

noncomputable section
open Function Filter Set Topology Complex Metric
namespace Hilbert16.Flags.Layout
open Transfer
variable {α Y : Type} {l : Filter α} {f : Frame α} {n N : ℕ} (L : Layout f l n)
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y] [CompleteSpace Y]
  (bg : Fin (n+1) → Y → ℂ) (w : Y) (F : Point n Y → ℂ)

def shiftedInput (a : Point n Y × ℂ) := L.trialPoint bg w a.1 a.2

def displacedField := F ∘ L.shiftedInput bg w

def nearest (x : Point n Y) := nearestZero (L.trialField bg w F x)

variable {L bg w F} {u : Point n Y} {i : Fin (n+1)} {S : RowFormula n Y} {r C : ℝ} {c : ℂ}

omit [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] in
lemma shiftedInput_analytic {p : Point n Y × ℂ}
    (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (L.shiftedInput bg w p).2) : AnalyticAt ℂ (L.shiftedInput bg w) p := by
  have ha : AnalyticAt ℂ (fun x : Point n Y × ℂ => x.1+x.2 • (0,w)) p :=
    analyticAt_fst.add (analyticAt_snd.smul analyticAt_const)
  exact (L.rebuild_analytic bg (w:=p.1+p.2 • (0,w)) hg).comp_of_eq ha rfl

lemma FrozenAt.perturbed {p : Point n Y × ℂ} (h : L.FrozenAt bg i F S N r C (L.shiftedInput bg w p))
    (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (L.shiftedInput bg w p).2) :
    ContDiffAt ℝ N (L.displacedField bg w F) p := by
  have he := (lowerPoint_analytic i _).comp (shiftedInput_analytic hg)
  exact h.regular he.restrictScalars.contDiffAt (.of_forall fun _ => L.rebuild_balanced bg _)

local notation "s" => L.nearest bg w F
local notation "K" => L.displacedField bg w F

omit [IsScalarTower ℝ ℂ Y] in
lemma nearest_smooth (hN : 0 < N)
    (hs : ‖s u‖ < r) (hz : K (u,s u) = 0)
    (ht : Implicit.Trial (L.trialField bg w F u) (DiscEstimate.gradient c⁻¹) (1/2) (closedBall 0 r))
    (hg : ∀ t,‖t‖ ≤ r → ContDiffAt ℝ N K (u,t)) :
    ContDiffAt ℝ N s u ∧ (∀ᶠ x in 𝓝 u, K (x,s x) = 0) ∧
      ∃ e : ℂ ≃L[ℝ] ℂ,(e : ℂ →L[ℝ] ℂ) = fderiv ℝ (L.trialField bg w F u) (s u) ∧
        ‖(e.symm : ℂ →L[ℝ] ℂ)‖ ≤ 2*‖DiscEstimate.gradient c⁻¹‖ := by
  have h := mem_closedBall_zero_iff.mpr hs.le
  obtain ⟨e,he,hh⟩ := ht.inverse h
  have hu (t : ℂ) (ht' : ‖t‖ ≤ r) (h₀ : K (u,t) = 0) : t = s u :=
    ht.injOn (mem_closedBall_zero_iff.mpr ht') h (h₀.trans hz.symm)
  have h₁ := nearestZero.smooth hN hs hz hu (hg _ hs.le) (fun _ h => (hg _ h).continuousAt) ⟨e,he⟩
  refine ⟨h₁.1,h₁.2,e,he,hh.trans_eq ?_⟩
  change _/(1-1/2) = _
  ring

end Hilbert16.Flags.Layout



