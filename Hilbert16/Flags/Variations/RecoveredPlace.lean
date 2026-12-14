module

public import Hilbert16.Flags.Intrinsic.BorderHeight

@[expose] public section

/-! On a seam or a flank the imaginary height of the
parameter is determined by the first free slot alone. -/

noncomputable section
open Filter Function Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response TrialSegment Spectrum Implicit
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {side : Bool} {y : ι→ℝ}
local notation "Y" => (ι→ℂ)
local notation "X" => Point n (ι→ℂ)
local notation "ℬ" => L.sampleBorder y bg i side
variable {M A B C p : ℝ} {d : ℕ}
  {P : L.TargetFamily m B («Y»:=ι→ℂ)} {Q : β → Gaussian.Request ι d}
  [l.NeBot] (hc : L.FreezeContext M y bg)

def recoveredPlace (z : X) := Complex.log (Complex.log (z.1 0))

omit [Fintype ι] [l.NeBot] in
theorem recover_angle (a : α) (b : Fin (n+1) → ℂ → ℂ) (t : ℂ) (ha : 0 < L.anchorLog 0 a)
    (ht : |t.im| ≤ 1) (hb : |(L.path a b 0 t).im| ≤ Real.pi/2) :
    (Complex.log (Complex.log (Complex.exp (L.path a b 0 t)))).im = t.im := by
  have hu := abs_le.mp hb
  have hv := abs_le.mp ht
  have hh : L.path a b 0 t = L.anchorLog 0 a * Complex.exp t := by
    rw [L.path_rule];simp [rule,L.zero_free,slow]
  rw [Complex.log_exp (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),hh,
    Complex.log_ofReal_mul ha (Complex.exp_ne_zero _),Complex.log_exp (by linarith [Real.two_le_pi]) (by linarith [Real.two_le_pi])]
  simp

include hc
theorem TargetFamily.TargetJets.part_place (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
    (hA : M ≤ A) (hp : 2 ≤ p) (i : Fin (n+1)) {δ : ℝ} (hδ : δ ∈ Ioc (0:ℝ) 1) :
    ∀ᶠ x in P.part A p i δ,(recoveredPlace (P.point x)).im = (P.place x).im := by
  rcases m.eq_or_neBot with hm|hm
  · simp [TargetFamily.part,hm]
  obtain ⟨_,T,_⟩ := h.fixedTest ht hc.analytic hc.symm hc.fixed hA univ_mem 0 hp
  have he : P.part A p i δ ≤ m := inf_le_left
  have hu := (T.part i hδ).mono_right ((T.family.active_zone i δ 0).trans (T.family.zone_le (Fin.zero_le i) 0))
  have hv := (ht.height.congr' (h.place.mono fun _ h => congrArg im h)).abs
  rw [abs_zero] at hv
  filter_upwards [T.same_point.filter_mono he,T.same.filter_mono he,P.far.anchors.filter_mono he,
    hu.eventually (T.family.here 0 (T.family.zone 0)),(hv.eventually_le_const one_pos).filter_mono he] with x hx ha hb hu ht
  rw [← hx]
  refine recover_angle (L:=L) (T.family.a x) (T.family.b x) (P.place x) ?_ ht ?_
  · rw [ha.1];exact zero_lt_one.trans_le hb.2
  exact ((T.family.D x).zone_sector 0 hu.1).2.2

theorem TargetFamily.TargetJets.border_place (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
    (hp : 2 ≤ p) (i : Fin (n+1)) (side : Bool) :
    ∀ᶠ x in P.border p i side,(recoveredPlace (P.point x)).im = (P.place x).im := by
  rcases m.eq_or_neBot with hm|hm
  · rw [show P.border p i side = ⊥ from bot_unique ((P.border_le ..).trans_eq hm)];simp
  obtain ⟨_,T,_⟩ := h.fixedTest ht hc.analytic hc.symm hc.fixed le_rfl univ_mem 0 hp
  exact (h.part_place hc ht le_rfl hp i ⟨one_pos,le_rfl⟩).filter_mono
    (T.border_part i side ⟨one_pos,le_rfl⟩ (.inl rfl))

theorem FreezeContext.recovered_height (i : Fin (n+1)) (side : Bool) :
    Rate (L.sampleBorder y bg i side) (height i) 0 (fun z => |(recoveredPlace z).im|⁻¹) ∧
    ∀ᶠ z in L.sampleBorder y bg i side,(recoveredPlace z).im ≠ 0 := by
  constructor
  · intro a ha β m _ d B C p P Q h ht hp
    filter_upwards [h.border_place hc ht hp i side,(h.border_height ht hc.analytic hc.symm hp i side).1 a ha] with x he hx
    change ‖|(recoveredPlace (P.point x)).im|⁻¹‖ ≤ _
    rw [he];exact hx
  intro β m _ d B C p P Q h ht hp
  filter_upwards [h.border_place hc ht hp i side,(h.border_height ht hc.analytic hc.symm hp i side).2] with x he hx
  rwa [he]

end Hilbert16.Flags.Layout
