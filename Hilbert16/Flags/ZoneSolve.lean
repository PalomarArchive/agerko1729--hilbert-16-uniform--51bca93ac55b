module

public import Hilbert16.Flags.WidePivot
public import Hilbert16.Flags.Zone.Swept

@[expose] public section

/-! Existence and uniqueness on receding trial discs
through the whole side. -/

noncomputable section
open Function Filter Set Topology Complex Metric Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Complexify Transfer DiscEstimate
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {B C A p : ℝ} {y : ι → ℝ} {bg : Fin (n+1) → (ι → ℂ) → ℂ}
  {w : ι → ℂ} {F : Point n (ι → ℂ) → ℂ} {c : ℂ}
  {P : L.TargetFamily m B (Y := ι → ℂ)} {Q : β → Gaussian.Request ι d}
  (h : P.BufferedZone A y bg Q C p) (hp : L.WidePivot y bg w F c A)
include h hp

lemma BufferedZone.tiny (N : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x in m,TinyJet (L.onPath bg F (P.anchor x) ((Q x).path y 1 0)) N ε (P.place x) := by
  obtain ⟨g,ha,hz,hj⟩ := hp.jets
  filter_upwards [hj P h N _ (half_pos he),h.recedes.tiny ha hz N (half_pos he),h.jets.place] with x h₁ h₂ h₃
  rw [h₃] at h₂
  simpa only [sub_add_cancel,add_halves] using h₁.add h₂

theorem BufferedZone.residual {N : ℕ} (hv : P.Vanishes Q y bg F N) :
    (fun x => L.trialField bg w F (P.point x) 0) =o[m] (P.discSize N) := by
  refine isLittleO_iff.mpr fun ε he => ?_
  filter_upwards [h.tiny hp N he,hv,h.jets.place,h.jets.target,h.jets.reach,h.recedes.accurate] with x h₁ h₂ h₃ h₄ h₅ h₆
  have he := h₁.vanishing h₂
  have hh : (Q x).path y 1 0 (P.place x) = P.ord x := by rw [← h₃,(Q x).hits _ _ one_ne_zero h₆,h₄]
  rw [onPath,hh] at he
  rw [trialField,h₅.point,L.joint_trial,zero_smul,add_zero,discSize,Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
  exact he

variable [l.NeBot] (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
include hg hs

theorem BufferedZone.swept (hd : p ≤ (d:ℝ)) :
    Tendsto (L.trialSweep bg w P.point) (discs m (P.discSize (d+3))) (L.wideFilter y bg A) := by
  let r := P.discSize (d+3)
  have hr : ∀ᶠ x in m,r x ≤ 1*|(Q x).place.im|^(d+3) := by
    filter_upwards [h.jets.place] with x hx
    rw [one_mul,hx];exact le_rfl
  have hh := h.jets.sweep_zone h.recedes hg hs w hr hp.pos h.order (lt_add_one p) hd h.zone
  have he := h.recedes.sweep w hr
  have ha := BufferedZone.mk (h.jets.sweep w hr) he (h.order.trans (lt_add_one p).le) (hh.mono fun _ h => h.1) (h.far.comp discs.base)
  exact (ha.arrives.congr' (h.jets.sweep_point w hr)).mono_right le_sup_right

omit h in
theorem solve_zone {Q : β → Gaussian.Request ι (d+2)} (h : P.BufferedZone A y bg Q C p) (hd : p ≤ (d:ℝ))
    (hv : P.Vanishes Q y bg F (d+3)) : ∃ s,P.Solves y bg w F s (d+3) (L.wideFilter y bg A) := by
  have hd' : 0 < d := by exact_mod_cast (show (0:ℝ) < d by linarith [h.order])
  have hu := BufferedZone.mk ((h.jets.drop (by omega)).drop hd') h.recedes.drop.drop h.order h.zone h.far
  exact solve_residual hg hp.profile (h.residual hp hv) (hu.swept hp hg hs hd)

end Hilbert16.Flags.Layout.TargetFamily
