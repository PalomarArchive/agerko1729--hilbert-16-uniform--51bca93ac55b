module

public import Hilbert16.Transfer.Root.Operator

@[expose] public section

/-! Recursion for the linearizing coordinate. Only the
force vertex can supply a resonant growth correction. -/

noncomputable section
namespace Hilbert16.Transfer.Sector.Root
open Set Filter Topology Function
variable {I Y : Type} {q Q z w : ℂ} {M b r s t x : ℝ} {σ : Bool}

namespace Law
variable (L : Law I) {i : I} {v u : Pitch} {n : ℕ} {p r' : Twig I} {F : Kernel}


def rank (i : I) (p : Twig I) : ℝ := if L.degree (.force i p)=1 then L.degree p else 0
lemma rank_bound (i : I) (p : Twig I) : |L.rank i p| ≤ 2 := by
  unfold rank
  split_ifs with h
  · rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (show L.degree p ≤ 2 by simp only [degree] at h; omega)
  norm_num

def parameter (L : Law I) (σ : Bool) (b : ℝ) : Twig I → Kernel
  | .seed => L.scaleTerm 0
  | .alter p => L.release σ b (L.level (.alter p)) (L.degree p) (-L.speed (L.degree p))
      ((L.scaleTerm (0,L.D)).times (L.parameter σ b p))
  | .force i p => L.release σ b (L.level (.force i p)) (L.degree (.force i p)) (-(L.degree p:ℝ))
      ((L.scaleTerm (L.pitch i)).times (L.parameter σ b p)).shift
  | .branch i p q => L.release σ b (L.level (.branch i p q)) (L.degree q) (L.rank i p)
      (((L.scaleTerm (L.pitch i)).times (L.parameter σ b p)).times (L.parameter σ b q)).shift

def resonance (σ : Bool) (b : ℝ) (i : I) (p : Twig I) :=
  ((L.scaleTerm (L.pitch i)).times (L.parameter σ b p)).scale (L.rank i p)

lemma parameter_common (σ τ : Bool) (b : ℝ) (p : Twig I) :
    (L.parameter σ b p).coeff=(L.parameter τ b p).coeff := by
  induction p with
  | seed => rfl
  | alter p ih =>
    refine release_common _ _ _ _ _ _ ?_
    simp [Kernel.times,ih]
  | force i p ih =>
    refine release_common _ _ _ _ _ _ ?_
    simp [Kernel.times,Kernel.shift,ih]
  | branch i p q hp hq =>
    refine release_common _ _ _ _ _ _ ?_
    simp [Kernel.times,Kernel.shift,hp,hq]

lemma resonance_common (σ τ : Bool) (b : ℝ) (i : I) (p : Twig I) :
    (L.resonance σ b i p).coeff=(L.resonance τ b i p).coeff := by
  simp only [resonance,Kernel.times,Kernel.scale,L.parameter_common σ τ b p]

def amount (p : Twig I) := (200*tax)^p.code.length
lemma amount_pos (p : Twig I) : 0 < amount p := by have := tax_one; unfold amount; positivity
@[simp] lemma amount_alter (p : Twig I) : amount (.alter p) = 200*tax*amount p := by
  simp [amount,Twig.code,pow_succ']
@[simp] lemma amount_force (i : I) (p : Twig I) : amount (.force i p) = 200*tax*amount p := by
  simp [amount,Twig.code,pow_succ']
@[simp] lemma amount_branch (i : I) (p q : Twig I) : amount (.branch i p q) = 200*tax*amount p*amount q := by
  simp [amount,Twig.code,pow_succ',pow_add,mul_assoc]

theorem parameter_guard (σ : Bool) (b : ℝ) (p : Twig I) :
    L.Guard σ b (L.level p) (L.parameter σ b p) (amount p) := by
  have ht := tax_one
  induction p with
  | seed => exact (L.active_guard 0).enlarge (by simp [amount,Twig.code]; linarith)
  | alter p ih =>
    have hp := amount_pos p
    have hf := (L.active_guard (0,L.D)).times ih (L.merge _ _)
    refine (guard_release (L:=L) hf (c:=1) (by norm_num) (by simp)).enlarge ?_
    rw [amount_alter]; nlinarith
  | force i p ih =>
    have hp := amount_pos p
    have hf := ((L.active_guard (L.pitch i)).times ih (L.merge _ _)).divide
    refine (guard_release (L:=L) hf (c:=3) (by norm_num) ?_).enlarge ?_
    · intro hn
      rw [abs_neg,abs_of_nonneg (Nat.cast_nonneg _)]
      exact L.impulse hn
    rw [amount_force]; nlinarith
  | branch i p q hp hq =>
    have ht' := mul_pos (amount_pos p) (amount_pos q)
    have hf := (((L.active_guard (L.pitch i)).times hp (L.merge _ _)).times hq (L.merge _ _)).divide
    refine (guard_release (L:=L) hf (c:=2) (by norm_num) ?_).enlarge ?_
    · exact fun hn => (L.rank_bound _ _).trans (by linarith [L.gap hn])
    rw [amount_branch]
    linarith only [mul_pos (zero_lt_one.trans_le ht) ht']

theorem resonance_guard (σ : Bool) (b : ℝ) (i : I) (p : Twig I) :
    L.Guard σ b (L.level (.force i p)) (L.resonance σ b i p) (amount (.force i p)) := by
  have ht := tax_one
  have hp := amount_pos p
  refine (((L.active_guard (L.pitch i)).times (L.parameter_guard σ b p) (L.merge _ _)).scale (L.rank i p)).enlarge ?_
  rw [amount_force,Complex.norm_real,Real.norm_eq_abs]
  nlinarith [L.rank_bound i p]

end Law
end Hilbert16.Transfer.Sector.Root

