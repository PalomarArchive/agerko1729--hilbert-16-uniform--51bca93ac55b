module

public import Hilbert16.Insertion.Ratios
public import Hilbert16.Insertion.RelativeWidth

@[expose] public section

/-! A divisor that is visible in powers of the active width is
stable to relative error across the displaced graph. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags
variable {ι : Type*} {l : Filter ι} {L : Floor l} {w : ι → ℝ} {M : ℝ}

theorem visible_root {B : Box} {n : ℕ} (W : Scales B n) (a : Exponent n) {p : ι → B.X × B.Y}
    (hh : ∀ᶠ i in l, |w i| ≤ M * L.r i) (h : L.Visible (W.monomial a ∘ p)) :
    ∃ k : ℕ, 0 < k ∧ Tendsto (fun i => w i / W.monomial (Scales.fraction a k) (p i)) l (𝓝 0) := by
  obtain ⟨k,c,hc,hv⟩ := h
  refine ⟨k+1,by omega,(power_zero (by omega : 0 < k+1)).mp ?_⟩
  have ht : Tendsto (fun i => M^(k+1)/c * L.r i) l (𝓝 0) := by simpa only [mul_zero] using L.zero.const_mul _
  apply squeeze_zero_norm' _ ht
  filter_upwards [hh,hv,L.pos] with i hi hv hr
  change c * L.r i^k ≤ ‖W.monomial a (p i)‖ at hv
  rw [Real.norm_of_nonneg (W.pos _ _).le] at hv
  rw [div_pow,fraction_power _ _ (by omega : 0 < k+1),norm_div,norm_pow,Real.norm_eq_abs,
    Real.norm_of_nonneg (W.pos _ _).le]
  calc
    _ ≤ |w i|^(k+1) / (c * L.r i^k) := div_le_div_of_nonneg_left (by positivity) (by positivity) hv
    _ ≤ (M*L.r i)^(k+1) / (c * L.r i^k) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hi _) (by positivity)
    _ = _ := by rw [mul_pow,pow_succ (L.r i)]; field_simp

variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {a : Exponent (D.n+1)} {A : B.Axis} {F : B.Scalar} {m : ℕ} (C : A.Contacts F m)
  {p : ι → B.X × A.E}

theorem divisor_ratio (hg : G.Tame) (hf : BoundedSlope B.ranges (pivot C)) (ha : 0 < a)
    (hp : Tendsto p l A.rest.ranges) (hw : Tendsto w l (𝓝 0))
    (hh : ∀ᶠ i in l, |w i| ≤ M * L.r i)
    (hv : L.Visible (baseWidth C G a ∘ p) ∨ L.Visible (fun i => movedWidth C G a (p i,w i))) :
    Tendsto (fun i => movedWidth C G a (p i,w i) / baseWidth C G a (p i)) l (𝓝 1) := by
  have ht : ∃ k : ℕ, 0 < k ∧ Tendsto (fun i => movedWidth C G (Scales.fraction a k) (p i,w i) /
      baseWidth C G (Scales.fraction a k) (p i)) l (𝓝 1) := by
    rcases hv with hv|hv
    · obtain ⟨k,hk,he⟩ := visible_root G.W a (p := StateGraph.embed C ∘ p) hh hv
      exact ⟨k,hk,relative_base C hg hf (Scales.fraction_pos ha hk) hp hw he⟩
    obtain ⟨k,hk,he⟩ := visible_root G.W a (p := fun i => realize C (p i,w i)) hh hv
    exact ⟨k,hk,relative_moved C hg hf (Scales.fraction_pos ha hk) hp hw he⟩
  obtain ⟨k,hk,he⟩ := ht
  simpa only [one_pow,div_pow,movedWidth,baseWidth,comp_apply,fraction_power _ _ hk] using he.pow k

end Hilbert16.Insertion
