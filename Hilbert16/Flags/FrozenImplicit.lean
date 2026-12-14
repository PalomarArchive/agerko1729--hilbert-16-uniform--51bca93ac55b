module

public import Hilbert16.Flags.FreezeSite
public import Hilbert16.Flags.ScalarJetRoot

@[expose] public section

/-! Composition with a lower-scale chart transmits the
exponentially small Wirtinger defect to its regular root. -/

noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.Layout
open Transfer CauchyGreen
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n N : ℕ} {L : Layout f l n}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y] [CompleteSpace Y]
  {z : β → Point n Y} {i : Fin (n+1)} {t : β → ℂ}
  {bg : Fin (n+1) → Y → ℂ} {F : Point n Y → ℂ} {S : RowFormula n Y}

namespace FreezeSite
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  {q : β → E → Point n Y} {x : β → E}
local notation "Z" => (fun a => q a (x a))
local notation "V" => overhead i Z t
local notation "W" => frozenLoss i S N Z

omit [CompleteSpace Y] [IsScalarTower ℝ ℂ E] in
theorem chart (h : L.FreezeSite m bg i F S Z t N) (hb : ∀ᶠ a in m,∀ᶠ w in 𝓝 (x a),L.Balanced bg (q a w))
    (he : ExpJets m V N (fun a => lowerPoint i ∘ q a) x)
    (ha : ∀ᶠ a in m,AnalyticAt ℂ (lowerPoint i ∘ q a) (x a)) :
    ExpJets m V N (fun a => F ∘ q a) x ∧ ∃ G : β → E → ℂ,
      (∀ᶠ a in m,AnalyticAt ℂ (G a) (x a)) ∧ JetLoss m V W N (fun a => F ∘ q a - G a) x := by
  obtain ⟨r,_,C,hf⟩ := h.samples
  have hr : ∀ᶠ a in m,S.live ∘ lowerPoint i ∘ q a =ᶠ[𝓝 (x a)] F ∘ q a := by
    filter_upwards [hf,ha,hb] with a hf ha hb
    exact (hf.read ha.continuousAt hb).symm
  have hd := h.live.comp (x:=x) (f:=fun a => lowerPoint i ∘ q a) he h.late
  let G := fun a => S.frozen (Z a) ∘ lowerPoint i ∘ q a
  refine ⟨hd.congr hr,G,(hf.and ha).mono (fun _ h => h.1.hol.comp_of_eq h.2 rfl),?_⟩
  have hs := h.loss.comp (x:=x) (f:=fun a => lowerPoint i ∘ q a) he h.late
  exact hs.congr (hr.mono fun _ h => h.sub .rfl)

end FreezeSite

namespace FreezeSite
variable {q : β → ℂ × ℂ → Point n Y} {a : β → ℂ} {s : β → ℂ → ℂ}
local notation "P" => (fun x => (a x,s x (a x)))
local notation "Z" => (fun x => q x (P x))
local notation "V" => overhead i Z a
local notation "K" => (fun x => F ∘ q x)
local notation "W" => frozenLoss i S (N+1) Z

omit [CompleteSpace Y] in
theorem implicit (h : L.FreezeSite m bg i F S Z a (N+1)) (hb : ∀ᶠ x in m,∀ᶠ w in 𝓝 (P x),L.Balanced bg (q x w))
    (he : ExpJets m V (N+1) (fun x => lowerPoint i ∘ q x) P)
    (ha : ∀ᶠ x in m,AnalyticAt ℂ (lowerPoint i ∘ q x) (P x))
    (hz : ∀ᶠ x in m,∀ᶠ w in 𝓝 (a x), K x (w,s x w) = 0)
    (hs : ∀ᶠ x in m,ContDiffAt ℝ (N+1:ℕ) (s x) (a x))
    (hu : ExpBound m V (fun x => s x (a x)))
    (hc : ∃ d : (ℂ →L[ℝ] ℂ)ˣ,Tendsto (fun x => ds (K x) (P x)) m (𝓝 (d:ℂ →L[ℝ] ℂ))) :
    ExpJets m V (N+1) s a ∧ JetLoss m V W N (fun x => dbar (s x)) a ∧
    ∃ r > 0,∀ᶠ x in m,L.JetDamped i (Z x) r (∑ k ∈ Finset.range (N+1),‖iteratedFDeriv ℝ k (dbar (s x)) (a x)‖) := by
  obtain ⟨hF,G,hG,hd⟩ := h.chart (x:=P) hb he ha
  have hr : JetRoot m V N K s a := ⟨h.late,hz,hs,hF,hu,hc⟩
  have hv := hr.scalar hG hd
  refine ⟨hr.bound,hv,h.absorb (.of_forall fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) ?_⟩
  obtain ⟨C,hC⟩ := hv.size
  refine ⟨1+C,?_⟩
  filter_upwards [hC,(Real.tendsto_exp_atTop.comp h.late).eventually_ge_atTop ((N+1:ℕ):ℝ),hv.nonneg]
    with x hc he hw
  rw [add_mul,one_mul,Real.exp_add,mul_assoc]
  calc
    _ ≤ ∑ _ ∈ Finset.range (N+1),Real.exp (C*V x)*W x :=
      Finset.sum_le_sum (fun k hk => hc k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right he (by positivity)

end FreezeSite
end Hilbert16.Flags.Layout


