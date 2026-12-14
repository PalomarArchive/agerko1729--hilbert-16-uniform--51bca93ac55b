module

public import Hilbert16.Transfer.Residue.Grid

@[expose] public section

/-! Sector of logarithmic growth for the large clock, with
the second clock smaller in modulus and real part. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}
open scoped Classical
namespace Residue
variable {u v : Charge} {n : ℕ}
namespace Grid
variable {A T : ℝ} (R : Grid)

def Good (c : ℂ) := R.K*‖c‖ < 1/8 ∧ -‖c‖/8 < c.re
def Zone (A T : ℝ) (c z : ℂ) := R.Good c ∧ 0 < T ∧ 4*T < z.re ∧
  T*‖c‖ < (c*z).re ∧ R.K*(c*z).re < z.re/4 ∧ ‖z‖ < Real.exp (T*A/4)

lemma open_good : IsOpen {c | R.Good c} :=
  (isOpen_lt (continuous_const.mul continuous_norm) continuous_const).inter
    (isOpen_lt (continuous_norm.neg.div_const _) Complex.continuous_re)

lemma open_zone (A T : ℝ) : IsOpen {w : ℂ × ℂ | R.Zone A T w.1 w.2} := by
  have hr : Continuous (fun w : ℂ × ℂ => w.2.re) := Complex.continuous_re.comp continuous_snd
  have hs : Continuous (fun w : ℂ × ℂ => (w.1*w.2).re) :=
    Complex.continuous_re.comp (continuous_fst.mul continuous_snd)
  exact (R.open_good.preimage continuous_fst).inter ((show IsOpen {_w : ℂ × ℂ | 0 < T} from isOpen_const).inter
    ((isOpen_lt continuous_const hr).inter ((isOpen_lt (continuous_const.mul continuous_fst.norm) hs).inter
      ((isOpen_lt (continuous_const.mul hs) (hr.div_const _)).inter (isOpen_lt continuous_snd.norm continuous_const)))))

lemma re (a : Charge) (c z : ℂ) :
    total a c z = a.1*(z.re-R.K*(c*z).re)+R.shift a*(c*z).re := by
  rw [total,value,add_mul,mul_assoc,Complex.add_re,Complex.mul_re,Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,shift]
  ring

variable {R}
lemma Good.one (h : R.Good c) : ‖c‖ ≤ 1 := by
  linarith [h.1,mul_le_mul_of_nonneg_right R.one (norm_nonneg c)]

lemma Good.shape (h : R.Good c) (ha : a ∈ R.S) :
    a.1/2 ≤ ‖value a c‖ ∧ ‖value a c‖ ≤ 2*a.1+R.shift a * ‖c‖ := by
  obtain ⟨hp,hq⟩ := R.positive ha
  let X := (a.1:ℂ)
  let Y := (R.shift a:ℂ)*c
  have hx : ‖X‖ = a.1 := by simp [X,abs_of_nonneg hp]
  have hy : ‖Y‖ = R.shift a * ‖c‖ := by simp [Y,abs_of_nonneg hq]
  have hv : ‖X+Y-value a c‖ ≤ a.1/8 := by
    rw [show X+Y-value a c = X*(R.K:ℂ)*c by simp only [X,Y,shift,value,Complex.ofReal_add,Complex.ofReal_mul]; ring,
      norm_mul,norm_mul,hx,Complex.norm_real,Real.norm_of_nonneg R.kpos.le]
    linarith only [mul_le_mul_of_nonneg_left h.1.le hp]
  have ht : a.1 - R.shift a*‖c‖/8 ≤ ‖X+Y‖ := by
    refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_re_le_norm (X+Y)))
    simp only [X,Y,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    linarith only [mul_le_mul_of_nonneg_left h.2.le hq]
  have hh := norm_sub_norm_le Y (-X)
  rw [sub_neg_eq_add,add_comm Y X,norm_neg,hy,hx] at hh
  have hi := norm_sub_norm_le (X+Y) (value a c)
  have hj := norm_sub_norm_le (value a c) (X+Y)
  rw [norm_sub_rev] at hj
  constructor <;> linarith [norm_add_le X Y]

variable {L : Letters I}
lemma Good.spread (h : R.Good c) (hs : L.Generators R.S) (hp : L.Positive (height 0) (2*A)) (w : List I) :
    Spread A c (L.costs w) := by
  intro a k hk
  obtain ⟨u,hu,he⟩ := hp.spread w a k hk
  change 2*A*k.length ≤ (value u 0).re at he
  simp only [value,mul_zero,add_zero,Complex.ofReal_re] at he
  exact ⟨u,hu,by linarith [(h.shape (hs.costs w _ (hk.subset hu))).1]⟩

variable (h : R.Zone A T c z)
include h

lemma Zone.first : 0 < z.re := by linarith [h.2.1,h.2.2.1]
lemma Zone.second : 0 < (c*z).re := (mul_nonneg h.2.1.le (norm_nonneg _)).trans_lt h.2.2.2.1

lemma Zone.lower (ha : a ∈ R.S) : a.1*z.re/2 + R.shift a*(c*z).re ≤ total a c z := by
  rw [R.re]
  have hi := mul_le_mul_of_nonneg_left (show z.re/2 ≤ z.re-R.K*(c*z).re by linarith [h.first,h.2.2.2.2.1])
    (R.positive ha).1
  linarith

lemma Zone.angle (ha : a ∈ R.S) : T*‖value a c‖ ≤ total a c z := by
  obtain ⟨hp,hq⟩ := R.positive ha
  linarith [h.lower ha,mul_le_mul_of_nonneg_left (h.1.shape ha).2 h.2.1.le,
    mul_le_mul_of_nonneg_left h.2.2.2.1.le hq,mul_le_mul_of_nonneg_left h.2.2.1.le hp]

theorem Zone.cone (hA : 0 < A) (hs : L.Generators R.S) (hp : L.Positive (height 0) (2*A)) (w : List I) :
    Cone c z A T (L.costs w) :=
  ⟨hA,h.2.1.le,h.2.2.2.2.2.le.trans (le_mul_of_one_le_left (Real.exp_pos _).le (margin_ge _)),
    fun _ hu => h.angle (hs.costs _ _ hu),h.1.spread hs hp w⟩

end Grid
end Residue
end Hilbert16.Transfer.Cluster

