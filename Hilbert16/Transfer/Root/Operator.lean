module

public import Hilbert16.Transfer.Root.Model

@[expose] public section

/-! Canonical inverses for the state powers in the
linearization equation. -/

noncomputable section
namespace Hilbert16.Transfer.Sector.Root
open Set Filter Topology Function
variable {I Y : Type} {q Q z w : ℂ} {M b r s t x : ℝ} {σ : Bool}

namespace Law
variable (L : Law I) {i : I} {v u : Pitch} {n : ℕ} {p r' : Twig I} {F : Kernel}


def blank : Kernel := ⟨0,0⟩
def scaleTerm (L : Law I) (v : Pitch) := Kernel.mon (L.shape v).exp
def release (σ : Bool) (b : ℝ) (v : Pitch) (n : ℕ) (a : ℝ) (F : Kernel) :=
  if n=1 then blank else (F.scale a).invert (half σ b) (L.shape v).exp (L.speed n)

abbrev Guard (σ : Bool) (b : ℝ) (v : Pitch) := Valid (half σ b) (L.shape v) 96 2
def tax := 2+2*Plane.loss
lemma tax_one : 1 ≤ tax := by unfold tax; linarith [Plane.loss_pos]

lemma zero_guard (v : Pitch) : L.Guard σ b v blank 0 := by
  have he : (Kernel.mon (L.shape v).exp).scale 0 = blank := by
    simp [Kernel.scale,blank,Pi.zero_def]
  simpa only [he,norm_zero,zero_mul] using ((Valid.mon (half σ b) (L.shape v)
    (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (1:ℝ) ≤ 96)).scale 0)

lemma active_guard (v : Pitch) : L.Guard σ b v (L.scaleTerm v) 1 :=
  Valid.mon _ _ (by norm_num) (by norm_num)

variable {L} (h : L.Guard σ b v F M)
include h

lemma guard_release {a c : ℝ} (hc : 0 ≤ c) (ha : n ≠ 1 → |a| ≤ c*|L.speed n|) :
    L.Guard σ b v (L.release σ b v n a F) (tax*c*M) := by
  have hr := tax_one
  have hm := h.nonneg
  unfold release
  split_ifs with hn
  · exact (L.zero_guard _).enlarge (by positivity)
  have hg := L.gap hn
  refine ((h.scale a).invert (L.steep _ hn) (by linarith)).enlarge ?_
  rw [Complex.norm_real,Real.norm_eq_abs]
  change tax/|L.speed n| *(|a| *M) ≤ _
  rw [div_mul_eq_mul_div,div_le_iff₀ (zero_lt_one.trans_le hg)]
  linarith only [mul_le_mul_of_nonneg_left (ha hn) (show 0 ≤ tax*M by positivity)]

lemma ode_release (a : ℝ) (hz : z ∈ (half σ b).region) :
    let G := L.release σ b v n a F
    HasDerivAt G.funOf ((if n=1 then 0 else a*F.funOf z) - L.speed n*G.funOf z) z := by
  unfold release
  split_ifs with hN
  · simp [blank]
  exact (h.scale a).ode (L.steep _ hN) hz

omit h in
lemma release_common (σ τ : Bool) (b : ℝ) (v : Pitch) (n : ℕ) (a : ℝ) {F G : Kernel}
    (h : F.coeff=G.coeff) :
    (L.release σ b v n a F).coeff=(L.release τ b v n a G).coeff := by
  unfold release
  split_ifs
  · rfl
  funext j
  change (F.scale a).response _ _ j = (G.scale a).response _ _ j
  induction j with
  | zero => simp [Kernel.response,Kernel.scale,h]
  | succ j ih => rw [Kernel.response,Kernel.response,ih]; simp [Kernel.scale,h]

end Law
end Hilbert16.Transfer.Sector.Root

