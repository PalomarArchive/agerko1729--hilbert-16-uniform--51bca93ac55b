module

public import Hilbert16.Flags.Freezing.Compensation

@[expose] public section

/-! Off a higher core, the surviving cutoffs absorb arbitrary
powers of inverse height as well as fixed exponential growth. -/

noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β ι Y : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n N : ℕ}
  {L : Layout f l n} {i : Fin (n+1)} {z : Point n Y} {r C t K : ℝ}


lemma costHeight_nonneg (i : Fin (n+1)) (x : ℂ) : 0 ≤ costHeight i x := by
  unfold costHeight
  split
  · exact le_rfl
  exact Real.log_nonneg (le_add_of_nonneg_right (by positivity))

lemma jetPrice_mul {x : ℂ} (h : 0 ≤ (z.1 i).re) (C : ℝ) :
    jetPrice i z x C * (1+(z.1 i).re) = C*(1+(z.1 i).re+costHeight i x) := by
  have hp : 1+(z.1 i).re ≠ 0 := by linarith
  rw [jetPrice,mul_assoc,add_mul,one_mul,div_mul_cancel₀ _ hp]

lemma jetPrice_le {x : ℂ} (h : 0 ≤ (z.1 i).re) (hC : C ≤ K) :
    jetPrice i z x C ≤ jetPrice i z x K := by
  have hm := costHeight_nonneg i x
  exact mul_le_mul_of_nonneg_right hC (by positivity)

lemma jetPrice_grows {x : ℂ} (h : 0 ≤ (z.1 i).re) (hC : 0 ≤ C) : C ≤ jetPrice i z x C := by
  have hm := costHeight_nonneg i x
  exact le_mul_of_one_le_right hC (le_add_of_nonneg_right (by positivity))

lemma Compensation.smaller (h : L.Compensation i z r K) (hC : C ≤ K) : L.Compensation i z r C := by
  refine ⟨h.nonneg,fun j s hj ho hl hs => ?_⟩
  obtain ⟨hp,hk⟩ := h.dominates j s hj ho hl hs
  exact ⟨hp,(mul_le_mul_of_nonneg_right hC (by linarith [h.nonneg])).trans hk⟩

lemma costHeight_le {x : ℂ} {V : ℝ} (hV : 0 ≤ V) (hx : 1 ≤ |x.im| * Real.exp V) :
    costHeight i x ≤ 1+V := by
  unfold costHeight
  split
  · linarith
  have hh : 0 < |x.im| := pos_of_mul_pos_left (zero_lt_one.trans_le hx) (Real.exp_pos _).le
  have h : |x.im|⁻¹ ≤ Real.exp V := by rw [← one_div,div_le_iff₀ hh,mul_comm]; exact hx
  rw [Real.log_le_iff_le_exp (by positivity),Real.exp_add]
  have := mul_le_mul_of_nonneg_right (Real.add_one_le_exp 1) (Real.exp_pos V).le
  linarith [Real.one_le_exp_iff.mpr hV]

variable [m.NeBot] {A B U p e : ℝ} {d : Option ℝ}

theorem Moving.priced (T : L.Moving m A B U p d) (ord : β × ℂ → Y) (he : e ∈ Ioc (0:ℝ) 1) (k : ℕ)
    (hr : 0 < r) (C : ℝ) :
    ∀ᶠ x in T.points k (T.active i e), L.Compensation i (T.point ord x) r (jetPrice i (T.point ord x) x.2 C) := by
  let U := max 1 C
  have hu : 0 < U := one_pos.trans_le (le_max_left _ _)
  let t := r/2/U
  have ht := div_pos (half_pos hr) hu
  filter_upwards [(T.compensation ord i k (half_pos hr) (2*U)).filter_mono (T.active_zone i e k),
    (T.height_cost i k 1 ⟨one_pos,le_rfl⟩ ht).filter_mono (T.active_annulus i k he),
    T.here k (T.active i e)] with x hx hh hv
  refine ⟨hx.nonneg,fun j s hj ho hl hs => ?_⟩
  let D := T.D x.1
  let W := compensated j s (T.point ord x)
  have hw : D.Allowed i 1 x.2 W := by
    simp only [W,Moving.point,Moving.Z,TestPath.Z,compensated_eq]
    exact .cutoff i j s le_rfl (D.zone_sector i hv.1.1) hj ho hl hs ((D.motion i).buffer _ hv.1.1)
      (fun h => (lt_irrefl _ h).elim)
  obtain ⟨hp,hg⟩ := hx.dominates j s hj ho hl hs
  have hm := hh W hw
  rw [pow_one] at hm
  have hb := costHeight_le (i := i) (mul_nonneg ht.le hp.le) hm
  refine ⟨hp,?_⟩
  rw [jetPrice_mul hx.nonneg]
  have hC := costHeight_nonneg i x.2
  refine (mul_le_mul_of_nonneg_right (le_max_right 1 C) (by linarith [hx.nonneg])).trans ?_
  change U*(1+((T.point ord x).1 i).re+costHeight i x.2) ≤ r*W
  have h₁ := mul_le_mul_of_nonneg_left hb hu.le
  change U*costHeight i x.2 ≤ U*(1+(r/2/U)*W) at h₁
  rw [mul_add,mul_one,← mul_assoc,mul_div_cancel₀ _ hu.ne'] at h₁
  change 2*U*(1+((T.point ord x).1 i).re) ≤ r/2*W at hg
  linarith [mul_nonneg hu.le hx.nonneg]

end Hilbert16.Flags.Layout
