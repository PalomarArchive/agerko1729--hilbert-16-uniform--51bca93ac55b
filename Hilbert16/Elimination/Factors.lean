module

public import Hilbert16.Elimination.Dominance

@[expose] public section

/-!
# Changes of numerical floor (§8.89, steps 2, 5, 6)

The floor after a transverse promotion can differ from the
inherited floor. Bounds are transferred only in the direction
justified by visibility.
-/

noncomputable section
open Filter Function Set Topology
namespace Hilbert16.Elimination.Floor
variable {ι κ : Type*} {l : Filter ι} {k : Filter κ} {D L : Floor l}
  {E : Type*} [NormedAddCommGroup E] {f g : ι → E} {s : κ → ι}

theorem Visible.pull (h : D.Visible f) (hs : Tendsto s k l) : (D.pull hs).Visible (f ∘ s) := by
  obtain ⟨n,c,hc,h⟩ := h
  exact ⟨n,c,hc,hs.eventually h⟩

theorem Negligible.pull (h : D.Negligible f) (hs : Tendsto s k l) :
    (D.pull hs).Negligible (f ∘ s) := fun n => hs.eventually (h n)

theorem Visible.nonzero (h : D.Visible f) : ∀ᶠ i in l, f i ≠ 0 := by
  obtain ⟨n,c,hc,h⟩ := h
  filter_upwards [h,D.pos] with i hi hp
  exact norm_pos_iff.mp ((mul_pos hc (pow_pos hp _)).trans_le hi)

theorem Visible.of_le (h : D.Visible f) (he : ∀ᶠ i in l, ‖f i‖ ≤ ‖g i‖) : D.Visible g := by
  obtain ⟨n,c,hc,h⟩ := h
  refine ⟨n,c,hc,?_⟩
  filter_upwards [h,he] with i hi he
  exact hi.trans he

theorem Negligible.congr (h : D.Negligible f) (he : f =ᶠ[l] g) : D.Negligible g := by
  intro n
  filter_upwards [h n,he] with i hi he
  rwa [← he]

theorem Visible.congr (h : D.Visible f) (he : f =ᶠ[l] g) : D.Visible g :=
  h.of_le (he.mono fun i hi => by rw [hi])

theorem Visible.transfer (h : L.Visible f) (hL : D.Visible L.r) : D.Visible f := by
  obtain ⟨n,c,hc,h⟩ := h
  obtain ⟨m,d,hd,hp⟩ := hL.pow n
  refine ⟨m,c*d,mul_pos hc hd,?_⟩
  filter_upwards [hp,L.pos,h] with i hp hl hi
  rw [Real.norm_eq_abs,abs_of_pos (pow_pos hl _)] at hp
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hp hc.le).trans hi

theorem Moderate.transfer (h : L.Moderate f) (hL : D.Visible L.r) : D.Moderate f := by
  obtain ⟨n,c,hc,h⟩ := h
  obtain ⟨m,d,hd,hp⟩ := hL.pow n
  refine ⟨m,c/d,div_pos hc hd,?_⟩
  filter_upwards [hp,L.pos,h] with i hp hl hi
  rw [Real.norm_eq_abs,abs_of_pos (pow_pos hl _)] at hp
  rw [le_div_iff₀ hd,mul_assoc,mul_comm (D.r i ^ m)]
  exact (mul_le_mul_of_nonneg_left hp (norm_nonneg _)).trans hi

theorem visible_of_limit {v : E} (ht : Tendsto f l (𝓝 v)) (hv : v ≠ 0) : D.Visible f := by
  have hp := norm_pos_iff.mpr hv
  refine ⟨0,‖v‖/2,half_pos hp,?_⟩
  simpa using ht.norm.eventually (eventually_ge_nhds (half_lt_self hp))

theorem moderate_of_limit {v : E} (ht : Tendsto f l (𝓝 v)) : D.Moderate f :=
  moderate_of_bounded (ht.norm.eventually (eventually_le_nhds (lt_add_one _)))

variable {u v w : ι → ℝ}

theorem Visible.mul (hu : D.Visible u) (hv : D.Visible v) : D.Visible (fun i => u i * v i) := by
  obtain ⟨n,c,hc,h⟩ := hu
  obtain ⟨m,d,hd,k⟩ := hv
  refine ⟨n+m,c*d,mul_pos hc hd,?_⟩
  filter_upwards [h,k,D.pos] with i hi ki hp
  rw [pow_add,mul_mul_mul_comm,norm_mul]
  exact mul_le_mul hi ki (by positivity) (norm_nonneg _)

theorem Visible.factor (hu : D.Visible u) (hv : D.Moderate v)
    (he : ∀ᶠ i in l, u i = v i * w i) : D.Visible w := by
  obtain ⟨n,c,hc,h⟩ := hu
  obtain ⟨m,d,hd,k⟩ := hv
  refine ⟨n+m,c/d,div_pos hc hd,?_⟩
  filter_upwards [h,k,he,D.pos] with i hi ki he hp
  rw [div_mul_eq_mul_div,div_le_iff₀ hd,pow_add,← mul_assoc]
  rw [he,norm_mul] at hi
  have hh := mul_le_mul_of_nonneg_right hi (pow_nonneg hp.le m)
  rw [mul_comm ‖v i‖,mul_assoc ‖w i‖] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left ki (norm_nonneg _))

theorem Negligible.factor (hu : D.Negligible u) (hv : D.Visible v)
    (he : ∀ᶠ i in l, u i = v i * w i) : D.Negligible w := by
  apply (hu.div hv).congr
  filter_upwards [he,hv.nonzero] with i hi hn
  rw [hi,mul_div_cancel_left₀ _ hn]

theorem Visible.of_pow {n : ℕ} (h : D.Visible (fun i => u i ^ n)) (hn : 0 < n)
    (ht : Tendsto u l (𝓝 0)) : D.Visible u := by
  apply h.of_le
  have hh := ht.norm
  rw [norm_zero] at hh
  filter_upwards [hh.eventually (eventually_le_nhds zero_lt_one)] with i hi
  simpa only [norm_pow,pow_one] using pow_le_pow_of_le_one (norm_nonneg (u i)) hi (show 1 ≤ n from hn)

theorem Visible.of_ratio (hv : D.Visible v) {c : ℝ}
    (ht : Tendsto (fun i => u i / v i) l (𝓝 c)) (hc : c ≠ 0) : D.Visible u := by
  refine (hv.mul (visible_of_limit ht hc)).congr ?_
  filter_upwards [hv.nonzero] with i hi
  exact mul_div_cancel₀ _ hi

end Hilbert16.Elimination.Floor
