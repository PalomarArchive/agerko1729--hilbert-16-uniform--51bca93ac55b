module

public import Hilbert16.Flags.TrialNearest

@[expose] public section

/-! Inactive inputs can be suppressed before evaluating
the nearest scalar solution, even when they stay outside
the region of control of the preceding analytic chart. -/

noncomputable section
open Function Filter Set Topology Complex Metric
namespace Hilbert16.Flags.Layout
open Transfer
variable {α Y : Type} {l : Filter α} {f : Frame α} {n N : ℕ} (L : Layout f l n)
  {i : Fin (n+1)} {u v : Point n Y} {bg : Fin (n+1) → Y → ℂ}

lemma lowerPoint_eq (h : ∀ j ≤ i,u.1 j = v.1 j) (h' : u.2 = v.2) :
    lowerPoint i u = lowerPoint i v := by
  refine Prod.ext (funext fun j => ?_) h'
  by_cases hj : j ≤ i <;> simp [lowerPoint,hj,h]

lemma lower_rebuild (h : ∀ j ≤ i,¬L.dep j → u.1 j = v.1 j) (h' : u.2 = v.2) :
    lowerPoint i (L.rebuild bg u) = lowerPoint i (L.rebuild bg v) := by
  refine lowerPoint_eq ?_ h'
  intro j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    intro hj
    change L.regenerated bg j u = L.regenerated bg j v
    by_cases hd : L.dep j
    · rw [L.regenerated_dep _ hd,L.regenerated_dep _ hd,h']
      refine congrArg (fun s => Complex.exp (s+bg j v.2)) (Finset.sum_congr rfl (fun k _ => ?_))
      by_cases h : L.coeff j k = 0
      · simp [h]
      have hk := (L.coeff_le_child h).trans_lt (L.child_lt hd)
      exact congrArg _ (ih k hk (hk.le.trans hj))
    rw [L.regenerated_free _ hd,L.regenerated_free _ hd,h _ hj hd]

variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y]
  {w : Y} {F : Point n Y → ℂ} {S : RowFormula n Y} {r C R : ℝ} {t : ℂ}
local notation "q" => L.trialPoint bg w
local notation "H" => L.trialField bg w F
local notation "g" => L.nearest bg w F

omit [NormedSpace ℝ Y] in
lemma mask_trial (h : lowerPoint i u = lowerPoint i v) (t : ℂ) :
    lowerPoint i (q u t) = lowerPoint i (q v t) := by
  have h' : u.2 = v.2 := by have he := congrArg Prod.snd h;exact he
  apply L.lower_rebuild _ (congrArg (fun s => s+t • w) h')
  intro j hj _
  have he := congrArg (fun z => z.1 j) h
  simpa [lowerPoint,hj] using he

variable {L}

lemma FrozenAt.mask (hf : L.FrozenAt bg i F S N r C (q u t))
    (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (q u t).2) :
    ∀ᶠ a in 𝓝 (u,t),∀ v,lowerPoint i a.1 = lowerPoint i v → H a.1 a.2 = H v a.2 := by
  have ha := (lowerPoint_analytic i _).comp (shiftedInput_analytic (p:=(u,t)) hg)
  filter_upwards [ha.continuousAt.eventually hf.reads] with a h v he
  exact (h _ (L.rebuild_balanced bg _) rfl).trans ((h _ (L.rebuild_balanced bg _) (L.mask_trial he _).symm).symm)

lemma nearest_mask (hs : ‖g u‖ < R) (hz : H u (g u) = 0)
    (hu : ∀ t,‖t‖ ≤ R → H u t = 0 → t = g u)
    (hf : ∀ t,‖t‖ ≤ R → ∃ r C,L.FrozenAt bg i F S N r C (q u t))
    (hg : ∀ t,‖t‖ ≤ R → ∀ j,L.dep j → AnalyticAt ℂ (bg j) (q u t).2) :
    ∀ v,lowerPoint i u = lowerPoint i v → g v = g u := by
  intro v he
  have h (t : ℂ) (ht : ‖t‖ ≤ R) : H u t = H v t := by
    obtain ⟨r,C,h⟩ := hf t ht
    exact (h.mask (hg t ht)).self_of_nhds v he
  exact nearestZero_eq hs.le ((h _ hs.le).symm.trans hz) (fun t ht hz => hu t ht ((h _ ht).trans hz))

end Hilbert16.Flags.Layout


