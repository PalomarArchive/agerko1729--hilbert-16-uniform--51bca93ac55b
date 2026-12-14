module

public import Hilbert16.Flags.BalancedJets
public import Hilbert16.Flags.TrialField

@[expose] public section

/-! Jets on a transverse line include the regenerated
scales. Their growth is bounded at the trial input. -/

noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ} (L : Layout f l n)
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y] [CompleteSpace Y]
  {i : Fin (n+1)} {V : β → ℝ} {z : β → Point n Y} {t : β → ℂ} {y : Y}
  (bg : Fin (n+1) → Y → ℂ) (w : Y)

omit [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] in
lemma lowerPoint_analytic (i : Fin (n+1)) (q : Point n Y) : AnalyticAt ℂ (lowerPoint i) q := by
  refine (AnalyticAt.pi fun j => ?_).prod analyticAt_snd
  by_cases h : j ≤ i
  · simp only [ite_eq_left h]
    exact ((ContinuousLinearMap.proj j : (Fin (n+1) → ℂ) →L[ℂ] ℂ).analyticAt _).comp analyticAt_fst
  simp only [ite_eq_right h];exact analyticAt_const

omit [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] in
lemma trial_analytic {q : Point n Y} {v : ℂ}
    (h : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (L.trialPoint bg w q v).2) : AnalyticAt ℂ (L.trialPoint bg w q) v := by
  have hu : AnalyticAt ℂ (fun t : ℂ => q + t • (0,w)) v := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  exact (L.rebuild_analytic bg (w:=q+v • (0,w)) h).comp_of_eq hu rfl

local notation "Q" => (fun a => L.trialPoint bg w (z a))

theorem trial_jets (N : ℕ) (hv : Tendsto V m atTop) (ht : Tendsto t m (𝓝 0))
    (hy : Tendsto (fun a => (Q a (t a)).2) m (𝓝 y)) (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) y)
    (h₀ : ∀ j ≤ i,ExpBound m V (fun a => (Q a (t a)).1 j)) :
    ExpJets m V N (fun a => lowerPoint i ∘ Q a) t ∧ ∀ᶠ a in m,AnalyticAt ℂ (lowerPoint i ∘ Q a) (t a) := by
  have ha : ∀ᶠ u in 𝓝 y,∀ j,L.dep j → AnalyticAt ℂ (bg j) u := by
    apply eventually_all.mpr;intro j
    by_cases h : L.dep j
    · exact (hg j h).eventually_analyticAt.mono fun _ h _ => h
    exact .of_forall fun _ h' => (h h').elim
  refine ⟨?_,(hy.eventually ha).mono fun a h => (lowerPoint_analytic _ _).comp (L.trial_analytic bg w h)⟩
  have hh : ∀ᶠ a in m,∀ᶠ u in 𝓝 (t a),L.Balanced bg (Q a u) :=
    .of_forall fun a => .of_forall fun u => L.rebuild_balanced bg _
  refine L.balanced_jets hv hh hy (fun j hj => (hg j hj).restrictScalars.contDiffAt) ?_ h₀ ?_
  · have hp : Tendsto (fun a => (z a).2) m (𝓝 y) := by
      have h := hy.sub (ht.smul_const w)
      change Tendsto (fun a => ((z a).2+t a • w)-t a • w) m (𝓝 (y-0 • w)) at h
      simpa only [add_sub_cancel_right,zero_smul,sub_zero] using h
    have hb : ExpBound m V (fun a => (z a).2) := ExpBound.bounded hv (hp.norm.eventually_le_const (lt_add_one _))
    have hc : AnalyticAt ℂ (fun u : ℂ => u • w) 0 := analyticAt_id.smul analyticAt_const
    exact (ExpJets.const (x:=t) _ hb).add (ExpJets.at_limit hv ht hc.restrictScalars.contDiffAt) hv
  intro j hj h
  have he (a) (u) : (Q a u).1 j = (z a).1 j := by simp [trialPoint,rebuild,L.regenerated_free bg h]
  exact (ExpJets.const (x:=t) _ (h₀ j hj)).congr (.of_forall fun a => .of_forall fun u => (he a _).trans (he a u).symm)

end Hilbert16.Flags.Layout

