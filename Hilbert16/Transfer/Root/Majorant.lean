module

public import Hilbert16.Transfer.Root.Masked

@[expose] public section

/-! Collecting the resonant terms and bounding the
derivative of the frozen coordinate. -/

noncomputable section
namespace Hilbert16.Transfer.Sector.Root
open Set Filter Topology Function
variable {I Y : Type} {q Q z w : ℂ} {M b r s t x : ℝ} {σ : Bool}

open Law
namespace Site
variable (A : Site I) (p : Twig I) {v : Twig I} {i : I}
variable {C ε μ κ : ℝ} (B : Budget A.L ε μ)
open scoped Classical


def capRate (r : I × Twig I) := A.cap (.force r.1 r.2) B
lemma rates : Summable (A.capRate B) ∧ ∑' i,A.capRate B i ≤ 3200*tax := by
  have he : Injective (fun r : I × Twig I => Twig.force r.1 r.2) :=
    fun _ _ h => Prod.ext (Twig.force.inj h).1 (Twig.force.inj h).2
  exact ⟨(A.caps B).comp_injective he,(tsum_comp_le_tsum_of_inj (A.caps B) (fun p => A.cap_pos p B) he).trans (A.cap_size B)⟩

def capKick := 1600*tax*(8*‖A.δ*A.q‖+2+1600*tax)
def J (κ : ℝ) (w z : ℂ) := ∑' p,cut κ (A.N p) (A.kick p w z)
def V (κ : ℝ) (w z : ℂ) := ∑' p,cut κ (A.N p) (A.sharp p w z)
def T (κ : ℝ) (w z : ℂ) := ∑' p,cut κ (A.N p) (A.delta p w z)

namespace Point
variable {A B} (h : A.Point B κ C w z)
include h

lemma kick_le (p : Twig I) : ‖cut κ (A.N p) (A.kick p w z)‖ ≤ A.capKick*B.W p := by
  let c := 1600*tax
  have hp : 0 ≤ c := by have := tax_one; unfold c; positivity
  have hi : 2*c ≤ A.capKick := by
    change 2*c ≤ c*(8*‖A.δ*A.q‖+2+c)
    nlinarith [norm_nonneg (A.δ*A.q)]
  have hj : c*c ≤ A.capKick := by
    change c*c ≤ c*(8*‖A.δ*A.q‖+2+c)
    gcongr; linarith [norm_nonneg (A.δ*A.q)]
  have hk : 8*c*‖A.δ*A.q‖ ≤ A.capKick := by
    change 8*c*‖A.δ*A.q‖ ≤ c*(8*‖A.δ*A.q‖+2+c)
    nlinarith
  have hu := B.nonneg p
  have hc (v) : A.cap v B ≤ c*B.W v := A.cap_le v B
  cases p with
  | seed =>
    simp only [kick,drift,zero_mul,cut,mul_zero,norm_zero]
    exact mul_nonneg ((by positivity : 0 ≤ 2*c).trans hi) hu
  | alter p =>
    rw [A.N_change,A.kick_alter,cut,mul_neg,norm_neg]
    refine ((h.delta p).small.trans (mul_le_mul_of_nonneg_right (hc _) (norm_nonneg _))).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hk hu)
    simp only [Budget.W,Twig.weight_change]
    exact le_of_eq (by ring)
  | force i p =>
    rw [A.kick_force,cut,mul_add,mul_neg,← mul_assoc _ _ z]
    refine (norm_add_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hi hu))
    rw [norm_neg,norm_mul _ z]
    have hv := ((h.active i).mul (h.sharp p)).small
    have hr := (h.rate p i).small.trans (hc _)
    have hx := mul_le_mul (mul_le_of_le_one_left (B.positive i) B.small) (hc p) (A.cap_pos p B) (B.positive i)
    refine (add_le_add (hv.trans hx) ((mul_le_of_le_one_right (norm_nonneg _) h.state).trans hr)).trans_eq ?_
    simp only [Budget.W,Twig.weight_force]
    ring
  | branch i p v =>
    rw [A.kick_branch,A.N_branch]
    have ht := ((h.rate p i).mul (h.reduced v)).small
    have hg := mul_le_mul (hc (.force i p)) (hc v) (A.cap_pos _ B) (mul_nonneg hp (B.nonneg _))
    refine ((ht.trans hg).trans_eq ?_).trans (mul_le_mul_of_nonneg_right hj hu)
    simp only [Budget.W,Twig.weight_force,Twig.weight_branch]
    ring

lemma sumJ : HasSum (fun p => cut κ (A.N p) (A.kick p w z)) (A.J κ w z) :=
  ((B.words.mul_left _).of_norm_bounded h.kick_le).hasSum
lemma sumV : HasSum (fun p => cut κ (A.N p) (A.sharp p w z)) (A.V κ w z) :=
  ((A.caps B).of_norm_bounded fun p => (h.sharp p).small).hasSum
lemma sumT : HasSum (fun p => cut κ (A.N p) (A.delta p w z)) (A.T κ w z) :=
  (((A.caps B).mul_right _).of_norm_bounded fun p => (h.delta p).small).hasSum
lemma sumR : HasSum (fun r : I × Twig I => cut κ (A.N (.force r.1 r.2)) (A.rate r.1 r.2 w)) (A.R κ w) :=
  ((A.rates B).1.of_norm_bounded fun r => (h.rate r.2 r.1).small).hasSum

lemma sumReduced : HasSum (fun p => cut κ (A.N p) (A.reduced p w z)) (A.U κ w z - z) := by
  refine (h.sumU.sub (hasSum_ite_eq (.seed:Twig I) z)).congr_fun ?_
  intro p
  rw [drop_seed]
  by_cases he : p=.seed
  · have hh : Gevrey.gate κ 0=1 := Gevrey.gate_one (by simpa using h.first)
    simp [he,N,level,cut,hh]
  simp [he]

lemma deviation : ‖A.U κ w z-z‖ ≤ 3200*tax*ε := by
  have hv := tax_one
  have hp := B.pos
  have hb (p : Twig I) : ‖cut κ (A.N p) (A.reduced p w z)‖ ≤ 1600*tax*ε*B.W p := by
    by_cases he : p=.seed
    · rw [he,drop_seed,ite_eq_left rfl,term_seed,sub_self,cut,mul_zero,norm_zero]
      have := B.nonneg (.seed:Twig I)
      positivity
    simpa only [cap,ite_eq_right he] using (h.reduced p).small
  refine (h.sumReduced.norm_le_of_bounded (B.words.hasSum.mul_left _) hb).trans ?_
  linarith only [mul_le_mul_of_nonneg_left B.size (by positivity : 0 ≤ tax*ε)]

end Point
end Site
end Hilbert16.Transfer.Sector.Root

