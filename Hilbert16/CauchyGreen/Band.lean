module

public import Hilbert16.CauchyGreen.Adjustment
public import Hilbert16.CauchyGreen.LogBounds
public import Hilbert16.CauchyGreen.Sides
public import Hilbert16.Maximum.Weights

@[expose] public section

/-! The geometry used by the two maximum principles, constructed from uncorrected
side and angle estimates and the holomorphic adjustments of §5.25. -/

noncomputable section

namespace Hilbert16.CauchyGreen

open Set Complex MeasureTheory Filter Topology Maximum

/-- The widened region needed for value estimates is smaller than the interval
of radii r used to prove stability of the sides. -/
def widened (b : ℝ) (v m : ℝ → ℝ) (δ : ℝ) := closedTube b (fun u => v u + δ / m u)

/-- Sufficient geometric estimates on the uncorrected scale and side function.
Here O is the outer domain and D is the domain of holomorphy of the adjustments. -/
structure Band where
  O : Set ℂ
  D : Set ℂ
  outerOpen : IsOpen O
  innerOpen : IsOpen D
  inner : D ⊆ O
  reflect : ∀ z ∈ O, conjCLE z ∈ O
  b : ℝ
  w : ℝ
  width : 0 ≤ w
  strip : ∀ z ∈ O, |z.im| < w / 2
  f : ℂ → ℂ
  L : ℂ → ℂ
  order : ℕ
  order_pos : 1 ≤ order
  hf : ContDiffOn ℝ order f O
  hL : ContDiffOn ℝ order L O
  f_conj : ∀ z ∈ O, f (conjCLE z) = conjCLE (f z)
  δ : ℝ
  δ_nonneg : 0 ≤ δ
  δ_small : δ ≤ 1 / 4
  scale : Adjustment O D order (Complex.exp ∘ f) δ
  side : Adjustment O D order L δ
  large : ∀ z ∈ O, 16 * δ ≤ Real.exp (f z).re
  v : ℝ → ℝ
  r : ℝ → ℝ
  m : ℝ → ℝ
  buffer : closedTube b (v + r) ⊆ D
  radius : ∀ u, b ≤ u → 0 < r u ∧ r u ≤ v u
  margin : ∀ u, b ≤ u → δ < m u ∧ δ < m u * r u
  zero : ∀ u, b ≤ u → vertical L u (v u) = 0
  slope : ∀ u, b ≤ u → ∀ t ∈ Ioo (v u - r u) (v u + r u),
    (fderiv ℝ L ⟨u, t⟩ I).re ≤ -m u
  below : ∀ u, b ≤ u → ∀ t, 0 ≤ t → t < v u - r u → δ < vertical L u t
  above : ∀ u, b ≤ u → ∀ t, v u + r u < t → (⟨u, t⟩ : ℂ) ∈ O → vertical L u t < -δ
  escape : Escapes (widened b v m δ) f
  angle : ∀ z ∈ widened b v m δ, |(f z).im| ≤ 9 * Real.pi / 16
  upper : ∀ z ∈ widened b v m δ, 0 ≤ z.im → -(Real.pi / 16) ≤ (f z).im
  lowerZ : ∀ z ∈ widened b v m δ, -(1 / 2) ≤ (Complex.exp (f z)).re
  upperL : ∀ z ∈ widened b v m δ, (L z).re ≤ 3 / 2 * Real.exp (f z).re

namespace Band
variable (P : Band)

def Ω := {z ∈ P.O | P.b < z.re ∧ 0 < (P.side.func z).re}
def ψ := proxyLog P.f P.scale.error
def W := widened P.b P.v P.m P.δ

lemma sideData : SideData P.O P.D P.b P.L P.side.error P.v P.r P.m P.δ where
  ho := P.outerOpen
  hs := P.inner
  hf := P.hL.differentiableOn (by exact_mod_cast Nat.ne_of_gt P.order_pos)
  he := (P.side.smooth.differentiable (by exact_mod_cast Nat.ne_of_gt P.order_pos)).differentiableOn
  symmetric := fun z hz => ⟨P.reflect z hz, by rw [P.side.symmetric z hz]; simp⟩
  buffer := P.buffer
  radius := P.radius
  margin := fun u hu => ⟨P.δ_nonneg.trans_lt (P.margin u hu).1, (P.margin u hu).2⟩
  zero := P.zero
  slope := fun u hu t ht => ⟨P.slope u hu t ht,
    (P.side.vertical_small P.order_pos _).trans_lt (P.margin u hu).1⟩
  error := fun z _ => (abs_re_le_norm _).trans (P.side.small z)
  below := P.below
  above := P.above

theorem domain : IsOpen P.Ω ∧ IsConnected P.Ω ∧ closure P.Ω ⊆ P.W ∧
    (∀ u, P.b < u → (u : ℂ) ∈ P.Ω) ∧
    (∀ z ∈ frontier P.Ω, (P.side.func z).re = 0 ∨ z.re = P.b) := by
  obtain ⟨k, hc, hp, he, h₁, h₂, _, h₃⟩ := P.sideData.exists_tube
  change tube P.b k = P.Ω at he
  rw [← he]
  refine ⟨h₁, h₂, ?_, ?_, h₃⟩
  · rw [closure_tube hc (fun u hu => (hp u hu).1)]
    rintro z ⟨hu, ht⟩
    have h := (abs_le.mp (hp z.re hu).2).2
    exact ⟨hu, ht.trans (by dsimp; linarith)⟩
  · intro u hu
    exact ⟨hu, by simpa using (hp u hu.le).1⟩

lemma W_inner : P.W ⊆ P.D := by
  rintro z ⟨hu, ht⟩
  have hm := P.δ_nonneg.trans_lt (P.margin z.re hu).1
  have hs : P.δ / P.m z.re ≤ P.r z.re :=
    (div_le_iff₀ hm).mpr (by rw [mul_comm]; exact (P.margin z.re hu).2.le)
  exact P.buffer ⟨hu, ht.trans (add_le_add_right hs _)⟩

lemma W_outer : P.W ⊆ P.O := P.W_inner.trans P.inner
lemma closure_W : closure P.Ω ⊆ P.W := P.domain.2.2.1
lemma closure_inner : closure P.Ω ⊆ P.D := P.closure_W.trans P.W_inner
lemma closure_outer : closure P.Ω ⊆ P.O := P.closure_inner.trans P.inner
lemma subset_W : P.Ω ⊆ P.W := subset_closure.trans P.closure_W

lemma rel_small {z : ℂ} (hz : z ∈ P.O) : ‖relative P.f P.scale.error z‖ ≤ 1 / 16 := by
  rw [relative_norm, norm_exp, div_le_iff₀ (Real.exp_pos _)]
  linarith [P.large z hz, P.scale.small z]

lemma exp_ψ {z : ℂ} (hz : z ∈ P.O) : Complex.exp (P.ψ z) = P.scale.func z :=
  exp_proxyLog ((P.rel_small hz).trans_lt (by norm_num))

lemma log_smooth : ContDiffOn ℝ P.order P.ψ P.O ∧ DifferentiableOn ℂ P.ψ P.D :=
  proxyLog_regular P.innerOpen P.inner P.hf P.scale.smooth.contDiffOn
    (fun _ h => (P.rel_small h).trans_lt (by norm_num)) P.scale.hol

lemma log_error {z : ℂ} (hz : z ∈ P.O) : ‖P.ψ z - P.f z‖ ≤ 3 / 32 := by
  have hs := P.rel_small hz
  have h := proxyLog_bound (hs.trans (by norm_num))
  rw [← relative_norm] at h
  exact h.trans (by linarith)

lemma log_conj {z : ℂ} (hz : z ∈ P.O) : P.ψ (conjCLE z) = conjCLE (P.ψ z) := by
  have hs := P.scale.symmetric z hz
  change Complex.exp (P.f (conjCLE z)) + P.scale.error (conjCLE z) =
    conjCLE (Complex.exp (P.f z) + P.scale.error z) at hs
  rw [P.f_conj z hz, map_add] at hs
  have he : Complex.exp (conjCLE (P.f z)) = conjCLE (Complex.exp (P.f z)) := Complex.exp_conj _
  rw [he] at hs
  exact proxyLog_conj (P.f_conj z hz) (add_left_cancel hs) ((P.rel_small hz).trans_lt (by norm_num))

lemma angle_error {z : ℂ} (hz : z ∈ P.O) : |(P.ψ z).im - (P.f z).im| ≤ Real.pi / 16 := by
  rw [← sub_im]
  exact ((abs_im_le_norm _).trans (P.log_error hz)).trans (by linarith [Real.two_le_pi])

lemma norm_scale {z : ℂ} (hz : z ∈ P.O) :
    |Real.exp (P.ψ z).re - Real.exp (P.f z).re| ≤ P.δ := by
  rw [← norm_exp, ← norm_exp, P.exp_ψ hz]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  simpa [Adjustment.func] using P.scale.small z

lemma upper_side {z : ℂ} (hz : z ∈ P.W) : (P.side.func z).re ≤ 2 * Real.exp (P.ψ z).re := by
  linarith [P.large z (P.W_outer hz), P.upperL z hz, (abs_le.mp (P.side.re_error z)).2,
    (abs_le.mp (P.norm_scale (P.W_outer hz))).1, P.δ_nonneg]

lemma lower_scale {z : ℂ} (hz : z ∈ P.W) : -1 ≤ (P.scale.func z).re := by
  have h := (abs_le.mp (P.scale.re_error z)).1
  simp only [Function.comp_apply] at h
  linarith [P.lowerZ z hz, P.δ_small]

lemma hol_closed {F : ℂ → ℂ} (h : DifferentiableOn ℂ F P.D) : DiffContOnCl ℂ F P.Ω :=
  ⟨h.mono (subset_closure.trans P.closure_inner), h.continuousOn.mono P.closure_inner⟩

/-- The barrier hypotheses are conclusions about the corrected domain and logarithm. -/
theorem geometry : Maximum.Geometry P.Ω P.ψ where
  bounded := leftBounded_of_strip fun z hz => ⟨hz.2.1.le, (P.strip z hz.1).le⟩
  holomorphic := P.hol_closed P.log_smooth.2
  escapes := by
    intro t
    obtain ⟨R, hR⟩ := P.escape (t + 1)
    refine ⟨R, fun z hz hr => ?_⟩
    have h := (abs_re_le_norm _).trans (P.log_error hz.1)
    rw [sub_re] at h
    linarith [(abs_le.mp h).1, hR z (P.subset_W hz) hr]
  width := by
    intro z hz
    have ha := abs_le.mp (P.angle z (P.closure_W hz))
    have hb := abs_le.mp (P.angle_error (P.closure_outer hz))
    rw [abs_le]
    constructor <;> linarith
  upper := by
    intro z hz ht
    linarith [P.upper z (P.closure_W hz) ht, (abs_le.mp (P.angle_error (P.closure_outer hz))).1]
  lower := by
    intro z hz ht
    have hz' : conjCLE z ∈ P.W := by simpa [W, widened, closedTube] using P.closure_W hz
    have h := P.upper (conjCLE z) hz' (by simpa using ht)
    rw [P.f_conj z (P.closure_outer hz), conjCLE_apply, conj_im] at h
    linarith [(abs_le.mp (P.angle_error (P.closure_outer hz))).2]

end Band
end Hilbert16.CauchyGreen
