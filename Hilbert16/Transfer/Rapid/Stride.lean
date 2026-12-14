module

public import Hilbert16.Transfer.Rapid.Packing

@[expose] public section

/-! Charge pairs with a substantial divisor. Close pairs with
bounded state fall into finitely many narrow layer windows. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}
open scoped Classical
namespace Rapid
variable {L : Letters I} {ω : ℝ} {j i m n : ℕ}

def mass (a : Charge) := max 1 a.2
lemma mass_pos (a : Charge) : 0 < mass a := zero_lt_one.trans_le (le_max_left _ _)
lemma mass_bound : mass (label ω i j) ≤ (i:ℝ)+1 := by
  unfold mass label; simp only; exact max_le (by linarith [Nat.cast_nonneg (α := ℝ) i]) (le_add_of_nonneg_right zero_le_one)

def distance (c : ℂ) (a b : Charge) := ‖value a c-value b c‖

lemma close_layer (s t : State) (h : s.degree=t.degree) (a : Charge) :
    ω*s.slow - ω*t.slow ≤ distance c (s.charge ω) a + distance c (t.charge ω) a := by
  have ht := Complex.abs_re_le_norm (value (t.charge ω) c-value a c)
  have hs := Complex.abs_re_le_norm (value (s.charge ω) c-value a c)
  have hu := (abs_le.mp hs).2
  have hv := (abs_le.mp ht).1
  unfold distance
  have he : (value (s.charge ω) c-value a c).re - (value (t.charge ω) c-value a c).re =
      ω*s.slow - ω*t.slow := by
    simp [State.charge,label,h,value]
  linarith

def Far (ω : ℝ) (c : ℂ) (l : List Charge) (i j : ℕ) :=
  ∀ s : State, s.charge ω ∈ l → 2*i+1 < s.degree →
    distance c (s.charge ω) (label ω i j) ≤ mass (s.charge ω) + mass (label ω i j) → s.slow ≤ 4*j

def color (i : ℕ) (s : State) : Fin (2*i+3) :=
  ⟨min (2*i+2) s.degree,Nat.lt_succ_of_le (min_le_left _ _)⟩

def steps (ω : ℝ) (i j : ℕ) := (2*i+3)*(2*(⌈8*((i:ℝ)+1)/ω⌉₊+6*j+1))

lemma Layers.short (R : Layers L ω) {w : List I} (hl : l.Subperm (L.costs w)) (ha : label ω i j ∈ l)
    (hf : Far ω c l i j) (hb : ∀ b ∈ l, distance c b (label ω i j) ≤ mass b + mass (label ω i j)) :
    l.length ≤ steps ω i j := by
  let d := ⌈8*((i:ℝ)+1)/ω⌉₊
  have hd : 8*((i:ℝ)+1) ≤ (d:ℝ)*ω := (div_le_iff₀ R.pos).mp (Nat.le_ceil _)
  rw [steps,show d+6*j+1 = (d+4*j)+2*j+1 by omega]
  refine R.packing hl ha (color i) fun s t hs ht he => ?_
  have he := congrArg Fin.val he
  change min (2*i+2) s.degree = min (2*i+2) t.degree at he
  by_cases h : 2*i+1 < s.degree
  · have hu := hf s hs h (hb _ hs)
    omega
  have hv : s.degree=t.degree := by omega
  have hh : (s.degree:ℝ) ≤ 2*i+1 := by exact_mod_cast (not_lt.mp h)
  have hw := close_layer (ω := ω) (c := c) s t hv (label ω i j)
  have hg (u : State) : mass (u.charge ω) ≤ (u.degree:ℝ)+1 := mass_bound
  have hi := mass_bound (ω := ω) (i := i) (j := j)
  have hh' : (t.degree:ℝ) ≤ 2*i+1 := hv ▸ hh
  have hp : s.slow ≤ t.slow+d := by
    apply Nat.cast_le (α := ℝ) |>.mp
    apply le_of_mul_le_mul_left _ R.pos
    rw [Nat.cast_add]
    linarith only [hd,hw,hi,hh,hh',hg s,hg t,hb _ hs,hb _ ht,Nat.cast_nonneg (α := ℝ) i]
  omega

end Rapid
end Hilbert16.Transfer.Cluster
