module

public import Hilbert16.Flags.DeckGate
public import Hilbert16.Flags.CostDisc

@[expose] public section

/-! A polynomial disc in the complex variable of a receding
deck is sampled in a slightly larger forward range. -/

noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}

namespace Deck
variable {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {A p ε δ : ℝ} {d k : ℕ} {i : Fin (n+1)}
local notation "Ω" => late m B
local notation "P" => D.sample bg B

open Metric

def projectDisc (x : (β × ℂ) × ℂ) : β × ℂ := (x.1.1,x.2)
def radius (k : ℕ) (x : β × ℂ) := |x.2.im|^(k+3)
def halo (m : Filter β) (B : ℝ) (k : ℕ) := surround (late m B) Prod.snd (radius k)

lemma radius.zero : Tendsto (radius k) Ω (𝓝 0) := by
  have ht := (late.height (m:=m) (B:=B)).abs.pow (k+3)
  rw [abs_zero,zero_pow (by omega)] at ht
  exact ht

lemma late.disc {r : β × ℂ → ℝ} (hr : Tendsto r Ω (𝓝 0)) :
    Tendsto projectDisc (surround Ω Prod.snd r) (late m (B+1)) := by
  refine late.arrives (late.far.comp surround.base) ?_ (surround.height hr late.height)
  filter_upwards [surround.base.eventually late.low,(surround.tilt (z:=Prod.snd) hr).eventually_const_le (by norm_num : (-1:ℝ) < 0)]
    with x hl ht
  linarith

lemma halo.proj : Tendsto projectDisc (halo m B k) (late m (B+1)) := late.disc radius.zero
lemma halo.root : Tendsto Prod.fst (halo m B k) Ω := surround.base

private lemma real_dist (a b : ℂ) : dist (a.re:ℂ) (b.re:ℂ) ≤ dist a b := by
  simp only [dist_eq_norm,← ofReal_sub,norm_real,Real.norm_eq_abs]
  exact abs_re_le_norm (a-b)

private lemma real_close {u t : ℂ} {s : ℝ} (h : dist u t ≤ s) :
    (u.re:ℂ) ∈ closedBall t (|t.im|+s) := by
  refine (dist_triangle _ (t.re:ℂ) _).trans ?_
  have ht : dist (t.re:ℂ) t = |t.im| := by
    rw [dist_comm,dist_eq_norm,DiscEstimate.vertical_norm]
  linarith [real_dist u t]

variable [l.NeBot] {M:ℝ}
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (h : D.Draft bg B y d) (u : D.Rows bg B A p d)
  (h' : D.Draft bg (B+1) y d) (u' : D.Rows bg (B+1) A (p+1) d)
  (hM : L.Fixed M) (hA : M ≤ A) (hp : 2 ≤ p) (hd : p+4 ≤ (d:ℝ)) (hk : p ≤ (k:ℝ))
local notation "X" => D.sample bg B
local notation "Y" => D.sample bg (B+1)
local notation "b" => TargetFamily.background X
local notation "a" => TargetFamily.anchor X
local notation "z" => TargetFamily.place X
local notation "σ" => (D.row (Fin.last n))
local notation "χ" => D.gates bg ε
local notation "e" => D.active bg B i A p
local notation "F" => (fun x : β × ℂ => D.seed (Prod.fst x))

omit [l.NeBot] in
include hg h' in
lemma Draft.disc {r : β × ℂ → ℝ} (hr : Tendsto r Ω (𝓝 0)) {j} (hj : L.dep j) :
    ∀ᶠ x in Ω, ∀ t ∈ closedBall x.2 (r x), ∀ v ∈ closedBall x.2 (r x),
      ‖b x j t - b x j v‖ ≤ ‖t-v‖ := by
  have hj := h'.bg_jets hg hj
  have h₀ : ∀ᶠ t in surround Ω Prod.snd r,
      DifferentiableAt ℝ (b t.1 j) t.2 ∧ ‖fderiv ℝ (b t.1 j) t.2‖ ≤ 1 := by
    filter_upwards [(late.disc hr).eventually hj.smooth,(late.disc hr).eventually ((hj.jets 1 one_pos (by omega)).eventually_le_const one_pos)] with t hx hq
    rw [norm_iteratedFDeriv_one] at hq
    exact ⟨hx.differentiableAt (by norm_num),hq⟩
  filter_upwards [surround.every.mp h₀] with x hx t ht v hv
  have he := (convex_closedBall x.2 (r x)).norm_image_sub_le_of_norm_fderiv_le
    (𝕜:=ℝ) (fun w hw => (hx w hw).1) (fun w hw => (hx w hw).2) hv ht
  simpa only [one_mul] using he

local notation "r" => (radius k (β:=β))
local notation "X'" => TargetFamily.reindex (TargetFamily.backOne X) (halo.root (k:=k))
local notation "Y'" => TargetFamily.reindex Y (halo.proj (k:=k))

omit [l.NeBot] in
include hg h' in
lemma Draft.flip {j} (hj : L.dep j) :
    ∀ᶠ t in halo m B k,
      ‖b t.1 j t.2 - b t.1 j t.1.2‖ ≤ r t.1 ∧
      ‖b t.1 j t.2.re - b t.1 j t.1.2.re‖ ≤ r t.1 := by
  have hr' : Tendsto (fun x => |x.2.im|+r x) Ω (𝓝 0) := by
    simpa only [comp_apply,abs_zero,zero_add] using (late.height (m:=m) (B:=B)).abs.add (radius.zero (k:=k))
  have ht := h'.disc hg hr' hj
  refine surround.every.mpr ?_
  filter_upwards [ht] with x hx w hw
  have hh := dist_nonneg.trans hw
  have hu : dist w (x.2) ≤ |(x.2).im|+r x := hw.trans (le_add_of_nonneg_left (abs_nonneg _))
  have he := hx _ hu _ (mem_closedBall_self (add_nonneg (abs_nonneg _) hh))
  have hf := hx _ (real_close hw) _ (real_close (by rw [dist_self];exact hh : dist (x.2) (x.2) ≤ r x))
  rw [← dist_eq_norm w] at he
  rw [← dist_eq_norm (w.re:ℂ)] at hf
  exact ⟨he.trans hw,hf.trans ((real_dist _ _).trans hw)⟩


omit [l.NeBot] in
include hg h' in
lemma Draft.motion : (X').MotionGap Y' ((X').heightPow k) := by
  have ht : ∀ t : (β × ℂ) × ℂ,r t.1 = 1 * ‖(X').heightPow k t‖ := by
    intro t
    change r t.1 = 1*‖r t.1‖
    rw [one_mul,Real.norm_of_nonneg (by unfold radius;positivity)]
  refine ⟨rfl,IsBigO.of_bound 1 ?_,fun j hj => IsBigO.of_bound 1 ?_,fun j hj => IsBigO.of_bound 1 ?_⟩
  · filter_upwards [surround.here] with t hu
    rw [Pi.sub_apply,← dist_eq_norm]
    exact hu.trans_eq (ht _)
  · filter_upwards [h'.flip hg hj] with t hu
    exact hu.1.trans_eq (ht _)
  filter_upwards [h'.flip hg hj] with t hu
  exact hu.2.trans_eq (ht _)

end Deck
end Hilbert16.Flags.Layout


