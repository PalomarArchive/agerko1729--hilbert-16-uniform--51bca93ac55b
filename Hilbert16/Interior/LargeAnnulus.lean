module

public import Hilbert16.Interior.AdditiveLayers

@[expose] public section

/-!
# Real endpoint domains for the large-action annular rule H

The slow factors range in a compact set. Uniform integration
uses only the fast factors of the residual, which vanishes
when all these factors are set to zero. Both lists, and also
one or both end lists of fast factors, can be empty.
-/

namespace Hilbert16.Interior.Additive.Annulus

open Dulac Filter Set Function
open scoped Topology

noncomputable section

variable {Q : Type} {m n : ℕ} (S : Profile m) (E : Profile n) (β : Amplitudes n)

abbrev Ordinary (Q : Type) (m : ℕ) := Q × Amplitudes m
abbrev Arg (Q : Type) (m n : ℕ) := Input (Ordinary Q m) n

def kernel : Residual (Arg Q m n) (Ordinary Q m) n where
  ordinary x := (x.1.1.1,powers S x.1.1.2 x.1.2.2 (line x.1.2.2 x.2.1))
  fast x := quick E β x.1.2.1 x.1.2.2 (line x.1.2.2 x.2.1)
  factor x := width x.1.2.2
  damping _ := 0

variable [NormedAddCommGroup Q] [NormedSpace ℝ Q] {f : KernelArg (Ordinary Q m) n → ℝ}
  {K : Set Q} {ρ R d : ℝ}

abbrev range (K : Set Q) (d : ℝ) : Set (Ordinary Q m) := K ×ˢ Metric.closedBall 0 d

variable (G : Envelope f (range K d) ρ R E)

structure At (w : Arg Q m n) : Prop where
  corner : Corner w.2.2
  inside : w.1.1 ∈ K
  slow : ‖w.1.2‖*Real.exp ‖S.r‖ ≤ d
  fast : ‖w.2.1‖*Real.exp ‖β‖ ≤ G.cap
  slope : ∀ i, |β i| ≤ lower w.2.2*E.r i

variable {S E β G} {w : Arg Q m n}

theorem At.regular (h : At S E β G w) {u : Plane} (hu : u ∈ Strip R) :
    Residual.At G (kernel S E β) w (width w.2.2) u := by
  let x := (w,u)
  let y := fun v : Arg Q m n × Plane => v.1.2.2
  let s := fun v : Arg Q m n × Plane => v.2.1
  have hy : AnalyticAt ℝ y x := analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)
  have hs : AnalyticAt ℝ s x := analyticAt_fst.comp analyticAt_snd
  have hl := (h.corner.analytic_line u.1).comp_of_eq (hy.prod hs) rfl
  have hW := h.corner.line_mem hu.1
  have ha (e r b) : AnalyticAt ℝ (fun v => Additive.fast e r b (y v) (line (y v) (s v))) x :=
    (h.corner.analytic_fast (h.corner.pos.trans_le hW.1) e r b).comp_of_eq (hy.prod hl) rfl
  have h₀ : AnalyticAt ℝ (fun v : Arg Q m n × Plane => v.1.1) x := analyticAt_fst.comp analyticAt_fst
  have h₁ : AnalyticAt ℝ (fun v : Arg Q m n × Plane => v.1.1.2) x := analyticAt_snd.comp h₀
  have h₂ : AnalyticAt ℝ (fun v : Arg Q m n × Plane => v.1.2.1) x :=
    analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst)
  refine ⟨(analyticAt_fst.comp h₀).prod (analyticAt_pi_iff.mpr fun i =>
      (analyticAt_pi_iff.mp h₁ i).mul (ha _ _ _)),
    analyticAt_pi_iff.mpr (fun i => (analyticAt_pi_iff.mp h₂ i).mul (ha _ _ _)),
    h.corner.analytic_width.comp_of_eq hy rfl,analyticAt_const,?_,?_,?_,le_rfl⟩
  · exact ⟨h.inside,mem_closedBall_zero_iff.mpr (h.corner.powers_bound S hW h.slow)⟩
  · exact G.controls (h.corner.quick_bound E β hu.1 h.fast h.slope)
  exact le_of_eq (abs_of_nonneg h.corner.width_nonneg)

theorem At.solve [CompleteSpace Q] (h : At S E β G w) {v : ℝ} (hv : |v| ≤ G.cap) :
    (w,v) ∈ valid ((kernel S E β).field f) ∧
      (∀ t ∈ Time, |solution ((kernel S E β).field f) (w,v) t| < R) ∧
      AnalyticAt ℝ (endpoint ((kernel S E β).field f)) (w,v) :=
  Residual.solve h.corner.width_nonneg hv (fun _ hu => h.regular hu)

structure Kit (f : KernelArg (Ordinary Q m) n → ℝ) (K : Set Q) (d ρ R : ℝ)
    (S : Profile m) (E : Profile n) (β : Amplitudes n) where
  G : Envelope f (range K d) ρ R E
  slowPos : 0 < d
  low : ℝ
  positive : 0 < low
  slope : ∀ i, |β i| ≤ low*E.r i

theorem kit (S : Profile m) (E : Profile n) (β : Amplitudes n)
    (hK : IsCompact K) (hd : 0 < d) (hρ : 0 < ρ) (hR : 0 < R)
    (hf : AnalyticOnNhd ℝ f (range K d ×ˢ Metric.closedBall 0 ρ ×ˢ Icc (-R) R)) :
    Nonempty (Kit f K d ρ R S E β) := by
  obtain ⟨G⟩ := Envelope.construct E (hK.prod (isCompact_closedBall ..)) hρ hR hf
  obtain ⟨q,hq,hb⟩ := threshold E β
  exact ⟨⟨G,hd,q,hq,hb⟩⟩

end
end Hilbert16.Interior.Additive.Annulus
