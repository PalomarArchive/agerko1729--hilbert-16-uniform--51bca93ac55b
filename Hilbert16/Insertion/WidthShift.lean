module

public import Hilbert16.Insertion.WidthRoot
public import Hilbert16.Insertion.ThickShift

@[expose] public section

/-! The root bound gives relative stability of a visible divisor
even if it is much smaller than the displacement. -/

noncomputable section
open Function Filter Set Topology Metric
namespace Hilbert16.Insertion.System
open Elimination Box Flags Reexpansion
variable {α : Type} (D : System α) {ι : Type*} {l : Filter ι} {c : Y D.f}
  {x y : ι → Space D.f} {L : Floor l} {M : ℝ}

variable {D} {f : Space D.f → ℝ} (h : D.Roots f)
include h

theorem Roots.pos (q) : 0 < f q := by
  obtain ⟨g,hg,_⟩ := h 1 one_pos
  rw [← (hg q).2,pow_one]; exact (hg q).1

theorem Roots.ratio (hx : Tendsto x l (D.box.drift ×ˢ 𝓝 c))
    (hd : ∀ᶠ i in l, ‖y i-x i‖ ≤ M * L.r i) (hv : L.Visible (f ∘ x)) :
    Tendsto (fun i => f (y i) / f (x i)) l (𝓝 1) := by
  obtain ⟨k,a,ha,hl⟩ := hv
  obtain ⟨g,hg,hs⟩ := h (k+1) (by omega)
  obtain ⟨b,hb⟩ := D.shift_bound (hs c).slope hx hd
  have he : Tendsto (fun i => (g (y i) - g (x i)) / g (x i)) l (𝓝 0) := by
    apply (power_zero (by omega : 0 < k+1)).mp
    have ht : Tendsto (fun i => b^(k+1)/a * L.r i) l (𝓝 0) := by simpa only [mul_zero] using L.zero.const_mul _
    apply squeeze_zero_norm' _ ht
    filter_upwards [hb,hl,L.pos] with i hb hl hr
    change a * L.r i^k ≤ ‖f (x i)‖ at hl
    rw [div_pow,(hg _).2,norm_div,norm_pow]
    calc
      _ ≤ ‖g (y i)-g (x i)‖^(k+1) / (a * L.r i^k) := div_le_div_of_nonneg_left (by positivity) (by positivity) hl
      _ ≤ (b*L.r i)^(k+1) / (a * L.r i^k) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hb _) (by positivity)
      _ = _ := by rw [mul_pow,pow_succ (L.r i)]; field_simp
  have ht := (he.add_const 1).pow (k+1)
  rw [zero_add,one_pow] at ht
  refine ht.congr' (Eventually.of_forall fun i => ?_)
  rw [sub_div,div_self (hg _).1.ne',sub_add_cancel,div_pow,(hg _).2,(hg _).2]

theorem Roots.visible (hx : Tendsto x l (D.box.drift ×ˢ 𝓝 c))
    (hd : ∀ᶠ i in l, ‖y i-x i‖ ≤ M * L.r i) (hv : L.Visible (f ∘ x)) :
    L.Visible (f ∘ y) :=
  ((Floor.visible_of_limit (h.ratio hx hd hv) one_ne_zero).mul hv).congr
    (Eventually.of_forall fun _ => div_mul_cancel₀ _ (h.pos _).ne')

end Hilbert16.Insertion.System
