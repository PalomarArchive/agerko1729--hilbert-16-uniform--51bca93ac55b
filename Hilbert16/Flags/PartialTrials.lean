module

public import Hilbert16.Flags.TrialProjection

@[expose] public section

/-! Pulling the intermediate solve back through a chart
only requires smoothness of the active inputs. -/

noncomputable section
open Function Filter Set Topology Complex Metric
namespace Hilbert16.Flags.Layout
open Transfer
variable {α Y : Type} {l : Filter α} {f : Frame α} {n N : ℕ} (L : Layout f l n)
  {i : Fin (n+1)} {u v : Point n Y} {bg : Fin (n+1) → Y → ℂ}

variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y]
  {w : Y} {F : Point n Y → ℂ} {S : RowFormula n Y} {r C R : ℝ} {t : ℂ}
local notation "Q" => L.trialPoint bg w
local notation "H" => L.trialField bg w F
local notation "g" => L.nearest bg w F

variable {L} [IsScalarTower ℝ ℂ Y] [CompleteSpace Y]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {x : E} (b : E → Point n Y) (a : E → ℂ)

omit [CompleteSpace E] in
lemma FrozenAt.along (hf : L.FrozenAt bg i F S N r C (Q (b x) (a x)))
    (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (Q (b x) (a x)).2)
    (hz : ContDiffAt ℝ N (lowerPoint i ∘ b) x) (hs : ContDiffAt ℝ N a x) :
    ContDiffAt ℝ N (fun z => H (b z) (a z)) x := by
  have he : (fun z => lowerPoint i (Q (b z) (a z))) = fun z => lowerPoint i (Q (lowerPoint i (b z)) (a z)) := by
    funext z
    exact L.mask_trial (u:=b z) (v:=lowerPoint i (b z)) (bg:=bg) (w:=w) (lowerPoint_eq (fun j hj => by simp [lowerPoint,hj]) rfl) (a z)
  have hd : AnalyticAt ℂ (lowerPoint i ∘ L.shiftedInput bg w) (lowerPoint i (b x),a x) :=
    (lowerPoint_analytic i _).comp (shiftedInput_analytic (p:=(lowerPoint i (b x),a x)) hg)
  have h : ContDiffAt ℝ N (lowerPoint i ∘ (fun z => Q (b z) (a z))) x := by
    change ContDiffAt ℝ N (fun z => lowerPoint i (Q (b z) (a z))) x
    rw [he]; exact (hd.restrictScalars.contDiffAt (n:=N)).comp x (hz.prodMk hs)
  exact hf.regular (q:=fun z => Q (b z) (a z)) h (.of_forall fun _ => L.rebuild_balanced bg _)

lemma nearest_along (hN : 0 < N) {c : ℂ}
    (hs : ‖g (b x)‖ < R) (hz : H (b x) (g (b x)) = 0)
    (ht : Implicit.Trial (H (b x)) (DiscEstimate.gradient c⁻¹) (1/2) (closedBall 0 R))
    (hf : ∀ t,‖t‖ ≤ R → ∃ r C,L.FrozenAt bg i F S N r C (Q (b x) t))
    (hg : ∀ t,‖t‖ ≤ R → ∀ j,L.dep j → AnalyticAt ℂ (bg j) (Q (b x) t).2)
    (he : ContDiffAt ℝ N (lowerPoint i ∘ b) x) :
    ContDiffAt ℝ N (g ∘ b) x ∧ ∀ᶠ z in 𝓝 x,H (b z) (g (b z)) = 0 := by
  let K := fun z : E × ℂ => H (b z.1) z.2
  have hu (t : ℂ) (ht' : ‖t‖ ≤ R) (h₀ : K (x,t) = 0) : t = g (b x) :=
    ht.injOn (mem_closedBall_zero_iff.mpr ht') (mem_closedBall_zero_iff.mpr hs.le) (h₀.trans hz.symm)
  have hh (t : ℂ) (ht : ‖t‖ ≤ R) : ContDiffAt ℝ N K (x,t) := by
    obtain ⟨_,_,h⟩ := hf t ht
    have h₁ : ContDiffAt ℝ N ((lowerPoint i ∘ b) ∘ Prod.fst) (x,t) := he.comp (x,t) contDiffAt_fst
    exact h.along (b ∘ Prod.fst) Prod.snd (x:=(x,t)) (hg t ht)
      h₁ contDiffAt_snd
  obtain ⟨e,he,_⟩ := ht.inverse (mem_closedBall_zero_iff.mpr hs.le)
  exact nearestZero.smooth (K:=K) hN hs hz hu (hh _ hs.le) (fun t ht => (hh t ht).continuousAt) ⟨e,he⟩

end Hilbert16.Flags.Layout



