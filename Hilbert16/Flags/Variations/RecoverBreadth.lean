module

public import Hilbert16.Flags.Variations.RecoveredPlace

@[expose] public section

/-! At level zero the angular breadth itself is determined by
the upper input, so a broad sector can be imposed on a pooled
family before deciding the order of contact. -/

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


def broadInput (i : Fin (n+1)) (w : X) :=
  i=0 → 1/8 ≤ |(recoveredPlace w).im| * ‖Complex.log (w.1 0)‖

omit [l.NeBot] [Fintype ι] in
theorem zero_log_norm (a : α) (b : Fin (n+1) → ℂ → ℂ) (t : ℂ) (ha : 0 < L.anchorLog 0 a)
    (hb : |(L.path a b 0 t).im| ≤ Real.pi/2) :
    ‖Complex.log (Complex.exp (L.path a b 0 t))‖ = L.rate a b 0 t.re := by
  have hu := abs_le.mp hb
  have hh (z) : L.path a b 0 z = L.anchorLog 0 a * Complex.exp z := by
    rw [L.path_rule];simp [rule,L.zero_free,slow]
  have he : L.realPath a b 0 = fun u => L.anchorLog 0 a * Real.exp u := by
    funext u
    change (L.path a b 0 u).re = _
    simp [hh,←Complex.ofReal_exp]
  rw [Complex.log_exp (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),hh,
    norm_mul,Complex.norm_real,Real.norm_of_nonneg ha.le,Complex.norm_exp,rate,he]
  exact ((Real.hasDerivAt_exp _).const_mul _).deriv.symm

variable {K : Set (ι→ℂ)} {T : P.Tested bg univ K 0 A p p}
include hc
theorem TargetFamily.TargetJets.part_breadth [m.NeBot] (h : P.TargetJets bg Q)
    (ht : Gaussian.Request.Receding Q y C m) (hA : M ≤ A) (hp : 2 ≤ p) :
    ∀ᶠ x in P.part A p 0 1,|(recoveredPlace (P.point x)).im| * ‖Complex.log ((P.point x).1 0)‖ =
      (T.family.D x).breadth 0 (P.place x) := by
  have he : P.part A p 0 1 ≤ m := inf_le_left
  have hu := (T.part 0 ⟨one_pos,le_rfl⟩).mono_right (T.family.active_zone 0 1 0)
  filter_upwards [T.same_point.filter_mono he,T.same.filter_mono he,P.far.anchors.filter_mono he,
    hu.eventually (T.family.here 0 (T.family.zone 0)),h.part_place hc ht hA hp 0 ⟨one_pos,le_rfl⟩]
    with x hx ha hb hu h
  rw [h,←hx]
  exact congrArg (fun b => |(P.place x).im| * b)
    (zero_log_norm (L:=L) (T.family.a x) (T.family.b x) (P.place x)
      (by rw [ha.1];exact zero_lt_one.trans_le hb.2) ((T.family.D x).zone_sector 0 hu.1).2.2)

theorem FreezeContext.broad_input (i : Fin (n+1)) (side : Bool) :
    ∀ᶠ w in L.sampleBorder y bg i side,broadInput i w := by
  intro β m _ d B C p P Q h ht hp
  by_cases hi : i=0
  · subst i
    obtain ⟨_,T,_⟩ := h.fixedTest ht hc.analytic hc.symm hc.fixed le_rfl univ_mem 0 hp
    have hv := (h.part_breadth (T:=T) hc ht le_rfl hp).filter_mono
      (T.border_part 0 side ⟨one_pos,le_rfl⟩ (.inl rfl))
    filter_upwards [eventually_map.mp (T.joins 0 side).2.broad,hv] with x hx hv _
    rw [hv];exact (by norm_num : (1:ℝ)/8 ≤ 1/4).trans hx
  exact .of_forall fun _ h => (hi h).elim

end Hilbert16.Flags.Layout
