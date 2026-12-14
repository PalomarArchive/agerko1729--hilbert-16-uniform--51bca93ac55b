module

public import Hilbert16.Flags.TravelRoute

@[expose] public section

/-! Testing a leading coefficient after subtraction of a regular target
and multiplication by a slowly growing function. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Gluing
variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k d : ℕ} {F G : β × ℂ → ℂ} {ε δ : ℝ}
  {Y : Type} [Zero Y] {R : β → TestPath.Bands Y} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
  (W : Fin (n+1) → β × ℂ → ℂ)


variable (F G)
structure TerminalProbe : Prop where
  offset : T.Regular 0 0 (T.zone 0) F
  factor : T.Regular 0 0 (T.zone 0) G
  slow : Subexponential (T.points 0 (T.zone 0)) (T.re 0) G

variable {T W F G} [m.NeBot] {c c' : ℂ} {a b : β × ℂ → ℂ}

theorem TerminalProbe.subexp (h : T.TerminalProbe F G) (k : ℕ) :
    ∀ᶠ ε in 𝓝[>] 0,Subexponential (T.points k (T.collar 0 ε)) (T.V 0) G := by
  filter_upwards [TestPath.small_parameters (by norm_num : (0:ℝ)<1/4)] with ε he t ht
  obtain ⟨C,hC⟩ := h.slow t ht
  refine ⟨C,?_⟩
  filter_upwards [hC.filter_mono ((T.collar_zone 0 k (TestPath.full he)).trans (T.later (Nat.zero_le k))),
    T.collar_size 0 k ε] with x hx hv
  have hu : T.re 0 x ≤ T.V 0 x := hv.2.2.trans (mul_le_of_le_one_left hv.1 (by linarith [he.2]))
  exact hx.trans (Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hu ht.le]))

theorem TerminalProbe.boundary (h : T.TerminalProbe F G)
    (ha : ∀ ε ∈ Ioc (0:ℝ) 1,T.Regular 0 k (T.core 0 ε) a)
    (he : ∀ᶠ ε in 𝓝[>] 0, Decays (T.points k (T.collar 0 ε)) (T.V 0) (a-b))
    (hl : T.Lateral ((b+F)*G) 1 c) (hr : T.Lateral ((b+F)*G) (-1) c') :
    c=c' ∧ Tendsto ((a+F)*G) (T.points (k+1) (T.core 0 1)) (𝓝 c) := by
  obtain ⟨ε,hε,hd,hv,hl,hr⟩ := (tiny.and (he.and ((h.subexp k).and (hl.and hr)))).exists
  have hh := hd.mul_subexponential hv
  rw [show (a-b)*G=(a+F)*G-(b+F)*G by ring] at hh
  have ho := (T.core_zone 0 k hε).trans (T.later (Nat.zero_le k))
  have hn := ((T.re_large 0 0).eventually_ge_atTop 0).filter_mono ho
  have hm := ((ha ε hε).add (h.offset.restrict ho) hn).mul (h.factor.restrict ho)
  obtain ⟨hs,hu⟩ := hm.estimate.limit hε (T.transfer_edge c hε hh 1 hl) (T.transfer_edge c' hε hh (-1) hr)
  exact ⟨hs,hu.mono_left (T.cores 0 _ hε)⟩

omit [m.NeBot] in
theorem TerminalProbe.scale
    (hh : ∀ᶠ x in T.points 0 (T.zone 0), AnalyticAt ℂ (sectionAt x.1 (T.Z 0)) x.2)
    (h : T.Regular 0 0 (T.zone 0) F) : T.TerminalProbe F (T.Z 0) := by
  have ht : Subexponential (T.points 0 (T.zone 0)) (T.re 0) (T.Z 0) := by
    intro a ha
    refine ⟨0,?_⟩
    filter_upwards [T.log_small 0 0 ha] with x hx
    change ‖Complex.exp (T.logScale 0 x)‖ ≤ _
    rw [Complex.norm_exp,Real.exp_le_exp]
    linarith
  exact ⟨h,.of_hol hh (.subexponential ht),ht⟩

end Hilbert16.Flags.Layout.Moving
