module

public import Hilbert16.Transfer.Rapid.Cone
public import Hilbert16.Transfer.Residue.Angle

@[expose] public section

/-! A logarithmic convergence domain for rapid damping.
On a nearly vertical slope use the slow projected charge in
the pair-deletion argument. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}
open scoped Classical
namespace Rapid
variable {L : Letters I} {ω : ℝ} {j i m n : ℕ}
open Residue
variable {δ B : ℝ} {N : ℕ} {u : Charge}

variable {A T : ℝ}

def Zone (A T : ℝ) (c z : ℂ) := 0 < T ∧ ‖z‖ < Real.exp (T*A/4) ∧ T < z.re ∧ 0 < (c*z).re ∧
  (‖c‖/2 < |c.im| ∨ (0 < c.re ∧ T*‖c‖ < (c*z).re))

lemma open_zone (A T : ℝ) : IsOpen {x : ℂ × ℂ | Zone A T x.1 x.2} := by
  unfold Zone
  change IsOpen ({x : ℂ × ℂ | 0 < T} ∩ ({x | ‖x.2‖ < Real.exp (T*A/4)} ∩
    ({x | T < x.2.re} ∩ ({x | 0 < (x.1*x.2).re} ∩ ({x | ‖x.1‖/2 < |x.1.im|} ∪
      ({x | 0 < x.1.re} ∩ {x | T*‖x.1‖ < (x.1*x.2).re}))))))
  refine IsOpen.inter ?_ (IsOpen.inter ?_ (IsOpen.inter ?_ (IsOpen.inter ?_ (IsOpen.union ?_ (IsOpen.inter ?_ ?_)))))
  all_goals exact isOpen_lt (by fun_prop) (by fun_prop)

lemma total_expand (a : Charge) (c z : ℂ) : total a c z = a.1*z.re+a.2*(c*z).re := by
  simp [total,value,add_mul,mul_assoc,Complex.mul_re]

variable (R : Layers L ω) (hω : 4*A ≤ ω)
include R

lemma Layers.positive (w : List I) (ha : a ∈ L.costs w) : 0 ≤ a.1 ∧ 0 ≤ a.2 := by
  obtain ⟨s,rfl,_⟩ := R.mem ha
  exact ⟨mul_nonneg R.pos.le (Nat.cast_nonneg _),Nat.cast_nonneg _⟩

include hω

lemma Layers.fast : L.Positive (height 0) (2*A) := by
  have hh (a : Charge) : height 0 a = a.1 := by change (value a 0).re = _; simp [value]
  refine ⟨by simp [hh,R.damp],fun i => ?_,fun i => ?_,fun i => ?_⟩
  · rw [hh,R.first]; exact mul_nonneg R.pos.le (Nat.cast_nonneg _)
  · rw [hh,R.second]; exact mul_nonneg R.pos.le (Nat.cast_nonneg _)
  rw [hh,hh,R.first,R.second]
  have hv : (1:ℝ) ≤ R.left i+R.right i := by exact_mod_cast R.step i
  change _ ≤ ω*(R.left i:ℝ) + ω*(R.right i:ℝ)
  linarith only [hω,mul_le_mul_of_nonneg_left hv R.pos.le]

theorem Zone.cone (h : Zone A T c z) (ha : 0 < A) (w : List I) :
    ∃ V, CostCone V c z A T (L.costs w) := by
  have hsmall : ‖z‖ ≤ margin A*Real.exp (T*A/4) :=
    h.2.1.le.trans (le_mul_of_one_le_left (Real.exp_pos _).le (margin_ge _))
  have hlow (a : Charge) (hu : a ∈ L.costs w) : T*a.1 ≤ total a c z := by
    rw [total_expand]
    obtain ⟨hp,hq⟩ := R.positive _ hu
    linarith [mul_le_mul_of_nonneg_left h.2.2.1.le hp,mul_nonneg hq h.2.2.2.1.le]
  have hs (b : Charge) (k : List Charge) (hv : (b::k).Subperm (L.costs w)) :
      ∃ a ∈ b::k,A*k.length ≤ a.1/2 := by
    obtain ⟨a,h₀,he⟩ := (R.fast hω).spread w _ _ hv
    change _ ≤ (value a 0).re at he
    simp only [value,mul_zero,add_zero,Complex.ofReal_re] at he
    exact ⟨a,h₀,by linarith⟩
  rcases h.2.2.2.2 with hv|⟨hc,hv⟩
  · refine ⟨fun a => a.1/2,ha,h.1.le,hsmall,?_,?_,hs⟩
    · exact fun a hh => (mul_le_mul_of_nonneg_left (half_le_self (R.positive _ hh).1) h.1.le).trans (hlow _ hh)
    intro b hb a hh
    have hz : c ≠ 0 := by rintro rfl; simp at hv
    have he := Grid.vertical.sector hv.le hz _ a b hb hh
    linarith [le_abs_self (b.1-a.1)]
  refine ⟨fun a => ‖value a c‖,ha,h.1.le,hsmall,?_,fun _ _ _ _ => norm_sub_norm_le _ _,?_⟩
  · intro a hh
    obtain ⟨hp,hq⟩ := R.positive _ hh
    have he := norm_add_le (a.1:ℂ) ((a.2:ℂ)*c)
    rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hp,Real.norm_of_nonneg hq] at he
    rw [total_expand]
    change T*‖(a.1:ℂ)+(a.2:ℂ)*c‖ ≤ _
    linarith only [mul_le_mul_of_nonneg_left he h.1.le,mul_le_mul_of_nonneg_left h.2.2.1.le hp,mul_le_mul_of_nonneg_left hv.le hq]
  intro b k hk
  obtain ⟨a,hh,ht⟩ := hs b k hk
  obtain ⟨hp,hq⟩ := R.positive _ (hk.subset hh)
  refine ⟨a,hh,ht.trans ?_⟩
  have he := (le_abs_self _).trans (Complex.abs_re_le_norm (value a c))
  have he' : (value a c).re = a.1+a.2*c.re := by simp [value,Complex.mul_re]
  rw [he'] at he
  linarith [mul_nonneg hq hc.le]

end Rapid
end Hilbert16.Transfer.Cluster
