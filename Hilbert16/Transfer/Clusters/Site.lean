module

public import Hilbert16.Transfer.Clusters.Transport

@[expose] public section

/-! Uniform absolute convergence of the transported terms and
their state and evolution derivatives. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}
namespace Mode
variable {L : Letters I} (S : Mode L)
variable {A M : ℝ} {t u : ℂ}

structure Site (A : ℝ) (t u : ℂ) : Prop where
  unit : ‖u‖ ≤ 1
  axis : ∃ T, L.Axis S.c (S.z-t) A T
  early : L.Generators (sector S.c t 0 le_rfl)

def field (t u : ℂ) := ∑' i, S.letter i t * u^L.degree i

namespace Site
variable {S} (h : S.Site A t u) {B : L.Budget A M} (hg : B.Fits S.g)

lemma initial {T} (hv : L.Axis S.c S.z A T) (hu : ‖u‖ ≤ 1) : S.Site A 0 u := by
  have he (a : Charge) : a ∈ sector S.c 0 0 le_rfl := by simp [sector,total]
  exact ⟨hu,⟨T,by simpa using hv⟩,⟨he _,fun _ => he _,fun _ => he _⟩⟩

lemma real {c z t : ℝ} (hc : S.c = c) (hz : S.z = z) (hA : 0 < A)
    (hp : L.Positive (height c) A) (ht : t ∈ Icc 0 z) (hu : ‖u‖ ≤ 1) : S.Site A t u := by
  have he (a : Charge) (h : 0 ≤ height c a) : a ∈ sector S.c t 0 le_rfl := by
    change 0*‖value a S.c‖ ≤ total a S.c t
    rw [hc,zero_mul]
    exact (mul_nonneg ht.1 (norm_nonneg _)).trans (real_sector _ _ ht.1 h)
  refine ⟨hu,⟨z-t,?_⟩,⟨he _ hp.damp,fun i => he _ (hp.left i),fun i => he _ (hp.right i)⟩⟩
  rw [hc,hz,← Complex.ofReal_sub]; exact hp.real hA (sub_nonneg.mpr ht.2)

include h

lemma power (j : ℕ) : ‖u^j‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) h.unit

omit h in
lemma left_exp {a} (ha : a ∈ sector S.c t 0 le_rfl) : ‖Complex.exp (-value a S.c*t)‖ ≤ 1 := by
  rw [exp_total,Real.exp_le_one_iff,neg_nonpos]
  exact (le_of_eq (zero_mul _).symm).trans ha

lemma right_exp (i : I) : ‖Complex.exp (-value (L.right i) S.c*(S.z-t))‖ ≤ 1 := by
  obtain ⟨_,ha⟩ := h.axis
  rw [exp_total,Real.exp_le_one_iff,neg_nonpos]
  exact (mul_nonneg ha.axis (norm_nonneg _)).trans (ha.angle.right i)

include hg

lemma letters (i : I) : ‖S.letter i t * u^L.degree i‖ ≤ B.weight i := by
  rw [letter,norm_mul,norm_mul,norm_mul]
  refine ((mul_le_of_le_one_right (by positivity) (h.power _)).trans
    (mul_le_of_le_one_right (by positivity) (h.right_exp _))).trans ?_
  exact (mul_le_of_le_one_right (norm_nonneg _) (left_exp (h.early.left i))).trans (B.fit_one hg i)

lemma field_sum : HasSum (fun i => S.letter i t*u^L.degree i) (S.field t u) :=
  (B.sum.of_norm_bounded (h.letters hg)).hasSum

lemma field_bound : ‖S.field t u‖ ≤ 1 :=
  ((h.field_sum hg).norm_le_of_bounded B.sum.hasSum (h.letters hg)).trans B.small.le

lemma gain_bound (w : List I) : ‖S.gain w t‖*(L.size w:ℝ) ≤ B.weightOf w := by
  obtain ⟨_,ha⟩ := h.axis
  have he := left_exp (h.early.charge w)
  have hm := margin_pos A
  have hi := ha.kernel w
  rw [gain,factor,norm_mul,norm_mul]
  refine le_trans ?_ (B.bounds hg w)
  gcongr
  · exact mul_le_of_le_one_right (norm_nonneg _) he
  exact hi.trans (by gcongr; exact B.large)

lemma read_bound (w : List I) : ‖S.read w t u‖ ≤ B.weightOf w := by
  rw [read,norm_mul]
  exact (mul_le_mul_of_nonneg_left ((h.power _).trans (Nat.one_le_cast.mpr (L.one_size w))) (norm_nonneg _)).trans
    (h.gain_bound hg w)

lemma deriv_bound (w : List I) : ‖S.deriv w t u‖ ≤ B.weightOf w := by
  rw [deriv,norm_mul,norm_mul,Complex.norm_natCast]
  exact ((mul_le_of_le_one_right (by positivity) (h.power _)).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (L.size_order w)) (norm_nonneg _))).trans (h.gain_bound hg w)

lemma loss_bound (w : List I) : ‖S.loss w t u‖ ≤ B.weightOf w := by
  cases w with
  | nil => simpa using B.wpos []
  | cons i w =>
    rw [cancellation,norm_mul,B.wcons,mul_comm (B.weight i)]
    exact mul_le_mul (h.deriv_bound hg w) (h.letters hg i) (norm_nonneg _) (B.wpos _)

lemma product (w : List I) : ‖S.deriv w t u * S.field t u‖ ≤ B.weightOf w := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (h.field_bound hg)).trans (h.deriv_bound hg w)

theorem zero : (∑' w, (S.deriv w t u * S.field t u - S.loss w t u)) = 0 := by
  have h₁ := B.summable.of_norm_bounded (h.product hg)
  have h₂ := B.summable.of_norm_bounded (h.loss_bound hg)
  rw [h₁.tsum_sub h₂,← tsum_cons h₂ (S.loss_nil t u),sub_eq_zero]
  exact tsum_congr fun w => by simp_rw [cancellation]; rw [tsum_mul_left]; rfl

end Site
end Mode
end Hilbert16.Transfer.Cluster

