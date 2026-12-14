module

public import Hilbert16.Flags.Segment.Shift
public import Hilbert16.Flags.Segment.Rate

@[expose] public section

/-! A single family of perturbed requests contains all sufficiently
short transverse segments, independently of their exponential rate.
Jet constants can therefore be chosen before the step length. -/

noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Response TrialSegment Implicit Gaussian Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {k : Filter γ}
  {f : Frame α} {n d : ℕ} {B A p C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β → Gaussian.Request ι d} {i j : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {P : L.TargetFamily m B (Y:=ι → ℂ)}

variable (P bg Q) (v : ι → ℂ)

def expanded (m : Filter β) := comap (Prod.fst : β × ℂ → β) m

instance [m.NeBot] : (expanded m).NeBot := by
  apply Filter.comap_neBot
  intro t ht
  obtain ⟨x,hx⟩ := Filter.nonempty_of_mem ht
  exact ⟨(x,0),hx⟩

def clip (d : ℕ) (w : β × ℂ) :=
  if ‖w.2 • v‖ ≤ |(P.place w.1).im|^(d+3) then w.2 else 0

def lens (d : ℕ) : L.TargetFamily (expanded m) B (Y:=ι → ℂ) :=
  P.slide bg tendsto_comap v (P.clip v d)

def lensRequest := requestSlide v (P.clip v d) Q Prod.fst

lemma clip_le (d : ℕ) (w : β × ℂ) : ‖P.clip v d w • v‖ ≤ |(P.place w.1).im|^(d+3) := by
  unfold clip
  split_ifs with h
  · exact h
  rw [zero_smul,norm_zero];positivity

variable {P bg Q}

lemma TargetJets.lens (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m) :
    (P.lens bg v d).TargetJets bg (P.lensRequest Q v) ∧
      Gaussian.Request.Receding (P.lensRequest Q v) y (C+1) (expanded m) ∧
      (P.lens bg v d).point =ᶠ[expanded m] fun w => L.trialPoint bg v (P.point w.1) (P.clip v d w) :=
  h.slide tendsto_comap v (P.clip v d) ht (.of_forall (P.clip_le v d))

variable (P) {q : Filter (β × ℂ)} {U : β × ℂ → ℝ} {a : ℝ}

lemma unclipped (d : ℕ) (hu : Tendsto U q atTop) (ha : 0 < a) (ht : Rate q U a Prod.snd)
    (hp : Rate q U 0 (fun w => |(P.place w.1).im|⁻¹)) (hn : ∀ᶠ w in q,(P.place w.1).im ≠ 0) :
    P.clip v d =ᶠ[q] Prod.snd := by
  have hh : Rate q U a (fun w => w.2 • v) :=
    ht.mul_slow (Rate.const hu v) (.of_forall fun w => (norm_smul _ _).le)
  have he : Rate q U a (fun w => ‖w.2 • v‖ * (|(P.place w.1).im|⁻¹)^(d+3)) :=
    hh.mul_slow (hp.slow_pow hu _) (.of_forall fun _ => by rw [norm_mul,norm_norm])
  filter_upwards [(he.vanishesAt hu ha).eventually_le_const one_pos,hn] with w hw hn
  unfold clip
  apply ite_eq_left
  rwa [inv_pow,← div_eq_mul_inv,div_le_one (pow_pos (abs_pos.mpr hn) _)] at hw

end Hilbert16.Flags.Layout.TargetFamily
