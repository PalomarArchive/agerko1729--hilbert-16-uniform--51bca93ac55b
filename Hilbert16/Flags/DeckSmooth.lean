module

public import Hilbert16.Flags.DeckEcho

@[expose] public section

/-! Defeat any fixed inverse power of the seam height with
a compensated cutoff. The highest stage has no such defect. -/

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

lemma late.absorb {q d : ℕ} (hd : q < d) (C : ℝ) : ∀ᶠ x in Ω,C*|x.2.im|^d ≤ |x.2.im|^q := by
  have ht := ((late.height (B:=B) (m:=m)).abs.pow (d-q)).const_mul C
  rw [abs_zero,zero_pow (by omega),mul_zero] at ht
  filter_upwards [ht.eventually_le_const one_pos] with x hx
  rw [show d = (d-q)+q by omega,pow_add,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hx (by positivity)).trans_eq (one_mul _)

omit [Fintype ι] in
lemma top_damping {t v} {w : Point n (ι→ℂ)} (hv : L.JetDamped (Fin.last n) w t v) : v = 0 := by
  cases hv with
  | zero => rfl
  | cutoff k s _ hk => exact ((Fin.le_last k).not_gt hk).elim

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
variable (j : ι)
local notation "g" => component D.seed j
local notation "W" => (fun t => component (D.row t) j)
local notation "G" => (fun x : β × ℂ => W i (Prod.fst x) - g (Prod.fst x))

include hg hs h u hM hA hp hd
lemma Rows.powers : ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ q:ℕ,∀ᶠ x in e δ,defectSize 2 (W i x.1) x.2 ≤ |x.2.im|^q := by
  obtain ⟨Q,C,hr,hQ⟩ := h.sampling
  filter_upwards [u.priced hg hs h hM hA hp hd (i:=i),u.defect i j,TestPath.small_parameters one_pos] with δ hc ht hδ q
  obtain ⟨t,ht,hu⟩ := ht
  rcases (Fin.le_last i).eq_or_lt with rfl|hj
  · exact hu.mono fun _ hu => (top_damping hu).trans_le (by positivity)
  filter_upwards [hu,hc t ht q,hQ.active_height hr hg hs hM hA hp hδ hj] with x hx hc hh
  exact hx.height hh hj.ne q hc

theorem Rows.disc_data : ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ N ≤ 2,∀ q < d,∀ᶠ x in e δ,
    DiscEstimate.DiscData N (G x) x.2 (2*|x.2.im|^q) := by
  filter_upwards [u.near i,u.powers hg hs h hM hA hp hd j (i:=i),u.regular i] with δ ht hh hv N hn q hq
  obtain ⟨C,ht⟩ := ht
  obtain ⟨K,hK⟩ := h.defect j
  have he : e δ ≤ Ω := TargetFamily.part_le
  filter_upwards [ht,hh q,hv,hK.filter_mono he,(late.absorb hq K).filter_mono he,
    (late.absorb (by omega : q < d+3) C).filter_mono he,h.jets.smooth.filter_mono he] with x ht hh hv hK hK' hC hw
  have hn' : (↑(N+1):WithTop ℕ∞) ≤ 3 := by exact_mod_cast (show N+1 ≤ 3 by omega)
  rw [two_mul]
  refine DiscEstimate.difference ((contDiffAt_pi.mp hv.1 j).of_le hn') ((contDiffAt_pi.mp hw j).of_le hn') ?_ ?_
  · exact ((norm_le_pi_norm (D.row i x.1 x.2 - D.seed x.1 x.2) j).trans (ht.trans hC)).trans (le_add_of_nonneg_right (by positivity))
  exact fun t ht => add_le_add ((defectSize_le (ht.trans hn)).trans hh) ((defectSize_le (ht.trans hn)).trans (hK.trans hK'))

end Deck
end Hilbert16.Flags.Layout

