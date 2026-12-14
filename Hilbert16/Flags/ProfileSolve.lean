module

public import Hilbert16.Flags.TrialTaylor
public import Hilbert16.Flags.TrimmedJets

@[expose] public section

/-! A nondegenerate signed pivot admits a unique correction
throughout each buffered family of finite-order trials. -/

noncomputable section
open Function Filter Set Topology Metric Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  (L : Layout f l n) {B C : ℝ} (y : ι → ℝ) (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℂ)
  (F : Point n (ι → ℂ) → ℂ)

def originFilter := ⨆ B : ℝ, map (fun p : (α × (ι → ℝ)) × ℝ =>
  L.jointPoint bg p.1.1 (p.2,lift p.1.2)) ((l ×ˢ 𝓝 y) ×ˢ 𝓟 (Ici (-B)))

structure PivotProfile (c : ℂ) (W₀ : Filter (Point n (ι → ℂ)) := L.interiorFilter bg (lift y)) : Prop where
  value : ∃ g,AnalyticAt ℂ g (lift y) ∧ g (lift y) = 0 ∧ L.ProfileJets bg (lift y) F g
  analytic : ∀ᶠ p in W₀,AnalyticAt ℂ F p
  unit : c ≠ 0
  speed : Tendsto (L.forced bg (0,w) F) W₀ (𝓝 c)
  cover : L.originFilter y bg ⊓ L.interiorFilter bg (lift y) ≤ W₀
  ordinary : Tendsto Prod.snd W₀ (𝓝 (lift y))

namespace TargetFamily
variable {L} (P : L.TargetFamily m B (Y := ι → ℂ)) {c : ℂ}

def discSize (N : ℕ) (x : β) := |(P.place x).im|^N

def Solves (s : β → ℂ) (N : ℕ) (W₀ : Filter (Point n (ι → ℂ)) := L.interiorFilter bg (lift y)) :=
  s =o[m] (P.discSize N) ∧
  Tendsto (fun x => L.trialPoint bg w (P.point x) (s x)) m W₀ ∧
  ∀ᶠ x in m,‖s x‖ ≤ P.discSize N x ∧ L.trialField bg w F (P.point x) (s x) = 0 ∧
    ∀ t,‖t‖ ≤ P.discSize N x → L.trialField bg w F (P.point x) t = 0 → t = s x

variable {P bg y w F} [l.NeBot] {Q : β → Gaussian.Request ι d}
  (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  {W₀ : Filter (Point n (ι → ℂ))} (hp : L.PivotProfile y bg w F c W₀)

def Vanishes (P : L.TargetFamily m B (Y := ι → ℂ)) (Q : β → Gaussian.Request ι d)
    (y : ι → ℝ) (bg : Fin (n+1) → (ι → ℂ) → ℂ) (F : Point n (ι → ℂ) → ℂ) (N : ℕ) :=
  ∀ᶠ x in m,∀ j < N,iteratedDeriv j (L.onPath bg F (P.anchor x) ((Q x).path y 1 0)) ((P.place x).re:ℂ) = 0

include h ht hg hs hp in
theorem TargetJets.residual {N : ℕ}
    (hc : ∀ᶠ x in m,P.place x ∈ L.targetCore (P.anchor x) (P.background x) B (Fin.last n) 1)
    (hv : P.Vanishes Q y bg F N) :
    (fun x => L.trialField bg w F (P.point x) 0) =o[m] (P.discSize N) := by
  obtain ⟨g,hg',hz,hj⟩ := hp.value
  refine isLittleO_iff.mpr fun ε he => ?_
  filter_upwards [h.tiny ht hg hs hc hj hg' hz N he,hv,h.place,h.target,h.reach,ht.accurate] with x h₁ h₂ h₃ h₄ h₅ h₆
  have he := h₁.vanishing h₂
  have hh : (Q x).path y 1 0 (P.place x) = P.ord x := by rw [← h₃,(Q x).hits _ _ one_ne_zero h₆,h₄]
  rw [onPath,hh] at he
  rw [trialField,h₅.point,L.joint_trial,zero_smul,add_zero,discSize,Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
  exact he

include hp hg in
omit [l.NeBot] in
theorem solve_residual {N : ℕ}
    (hr : (fun x => L.trialField bg w F (P.point x) 0) =o[m] (P.discSize N))
    (hq : Tendsto (L.trialSweep bg w P.point) (discs m (P.discSize N)) W₀) :
    ∃ s,P.Solves y bg w F s N W₀ := by
  have ha : ∀ᶠ u in 𝓝 (lift y),∀ j,L.dep j → AnalyticAt ℂ (bg j) u := by
    refine eventually_all.mpr fun j => ?_
    by_cases hj : L.dep j
    · exact (hg j hj).eventually_analyticAt.mono fun _ h _ => h
    exact .of_forall fun _ h => (hj h).elim
  have hd : ∀ᶠ p in discs m (P.discSize N),HasDerivAt (L.trialField bg w F (P.point p.1))
      (L.forced bg (0,w) F (L.trialSweep bg w P.point p)) p.2 := by
    filter_upwards [hq.eventually hp.analytic,(hp.ordinary.comp hq).eventually ha] with p ha ht
    exact L.trial_deriv bg w ht ha
  have ht := discs.trial (H := fun x => L.trialField bg w F (P.point x)) hp.unit hd (hp.speed.comp hq)
  have hu := hr.const_mul_left (2*c⁻¹)
  have hd {ε : ℝ} (he : 0 < ε) : ∀ᶠ x in m,2*‖c⁻¹*L.trialField bg w F (P.point x) 0‖ ≤ ε*‖P.discSize N x‖ := by
    filter_upwards [hu.bound he] with x hx
    rw [mul_assoc,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num] at hx
    exact hx
  have he : ∀ᶠ x in m,2*‖c⁻¹*L.trialField bg w F (P.point x) 0‖ ≤ P.discSize N x :=
    (hd one_pos).mono fun _ h => by simpa [discSize] using h
  obtain ⟨s,hs⟩ := discs.solve ht he
  refine ⟨s,isLittleO_iff.mpr fun ε he => ?_,hq.comp (discs.select (hs.mono fun _ h => h.2.1)),hs.mono fun _ h => h.2⟩
  exact (hs.and (hd he)).mono fun _ h => h.1.1.trans h.2

include hg hs in
theorem solve_buffered (hp : L.PivotProfile y bg w F c) {Q : β → Gaussian.Request ι (d+2)} (hd : 0 < d)
    (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
    {ε : ℝ} (he : 0 < ε)
    (hc : ∀ᶠ x in m,P.place x ∈ L.targetCore (P.anchor x) (P.background x) B (Fin.last n) (1+ε))
    (hv : P.Vanishes Q y bg F (d+3)) : ∃ s,P.Solves y bg w F s (d+3) := by
  have hu := (h.drop (by omega)).drop hd
  have hm := hc.mono fun _ h => (show _ ∈ L.targetCore _ _ B _ 1 from
    ⟨h.1,(le_add_of_nonneg_right he.le).trans h.2⟩)
  refine solve_residual hg hp (h.residual ht hg hs hp hm hv) (hu.trial_buffer ht.drop.drop hg hs w (R := 1) ?_ he hc)
  filter_upwards [hu.place] with x hx
  rw [one_mul,hx];exact le_rfl

end TargetFamily
end Hilbert16.Flags.Layout



