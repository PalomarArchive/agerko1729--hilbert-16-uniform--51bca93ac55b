module

public import Hilbert16.Flags.SelectedExposure
public import Hilbert16.Flags.FrozenImplicit

@[expose] public section

/-! The joint path and scalar trial in an exposed
chart have controlled jets through the active scale. -/

noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.Layout
open Transfer CauchyGreen
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n N : ℕ}
  (L : Layout f l n) (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℂ)
  {y : ι → ℂ} {i : Fin (n+1)} {F : Point n (ι → ℂ) → ℂ}
  {S : RowFormula n (ι → ℂ)} {a : β → α} {t b : β → ℂ} {φ : β → ℂ → ι → ℂ}

def aroundPoint (a : α) (φ : ℂ → ι → ℂ) (p : ℂ × ℂ) :=
  L.jointPoint bg a (p.1,φ p.1+p.2 • w)

variable {L bg w}

namespace Exposure
local notation "P" => (fun x => (t x,b x))
local notation "Q" => (fun x => L.aroundPoint bg w (a x) (φ x))
local notation "Z" => (fun x => Q x (P x))
local notation "V" => overhead i Z t

theorem joint (h : L.Exposure m bg y i F S a t Z N)
    (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) y) (hb : Tendsto b m (𝓝 0))
    (ha : ∀ᶠ x in m,AnalyticAt ℂ (φ x) (t x)) (hφ : ExpJets m V N φ t) :
    ExpJets m V N (fun x => lowerPoint i ∘ Q x) P ∧
      ∀ᶠ x in m,AnalyticAt ℂ (lowerPoint i ∘ Q x) (P x) := by
  have hx : ∀ᶠ p in 𝓝 y,∀ j,L.dep j → AnalyticAt ℂ (bg j) p := by
    apply eventually_all.mpr;intro j
    by_cases hj : L.dep j
    · exact (hg j hj).eventually_analyticAt.mono fun _ h _ => h
    exact .of_forall fun _ h => (hj h).elim
  have hv := h.site.late
  constructor
  · let L₁ := ContinuousLinearMap.fst ℝ ℂ ℂ
    let L₂ := ContinuousLinearMap.snd ℝ ℂ ℂ
    have hw : AnalyticAt ℂ (fun z : ℂ => z • w) 0 := analyticAt_id.smul analyticAt_const
    have he := ExpJets.at_limit hv hb (hw.restrictScalars.contDiffAt (n:=N))
    have hs : ExpJets m V N (fun x z => (Q x z).2) P :=
      (ExpJets.right_linear (x:=P) L₁ hφ hv).add (ExpJets.right_linear (x:=P) L₂ he hv) hv
    refine L.balanced_jets (q:=fun x => L.aroundPoint bg w (a x) (φ x)) (x:=P) hv
      (.of_forall fun x => .of_forall fun _ => L.joint_balanced bg _ _) h.ordinary
      (fun j hj => (hg j hj).restrictScalars.contDiffAt) hs h.scale ?_
    intro j hj hf
    have he := ExpJets.right_linear (x:=P) L₁ (h.jets j hj hf) hv
    apply he.congr
    refine .of_forall fun x => .of_forall fun u => ?_
    simp only [aroundPoint,jointPoint,L.jointPath_free hf (fun _ _ => 0),comp_apply]
    rfl
  filter_upwards [h.ordinary.eventually hx,h.free,ha] with x hx hf ha
  have h₁ : AnalyticAt ℂ (fun p : ℂ × ℂ => (p.1,φ x p.1+p.2 • w)) (P x) :=
    analyticAt_fst.prod ((ha.comp_of_eq analyticAt_fst rfl).add (analyticAt_snd.smul analyticAt_const))
  exact (L.joint_lower bg hx hf).comp_of_eq h₁ rfl

end Exposure
end Hilbert16.Flags.Layout

