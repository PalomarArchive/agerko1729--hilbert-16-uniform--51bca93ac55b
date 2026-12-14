module

public import Hilbert16.Transfer.Rapid.Space

@[expose] public section

/-! The exact state factors in a scalar transport word are
bounded by the product of the damping degrees of its charges. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}
open scoped Classical
namespace Rapid
variable {L : Letters I} {ω : ℝ} {j i m n : ℕ}

def load (l : List Charge) := (l.map mass).prod
@[simp] lemma load_cons (a l) : load (a::l)=mass a*load l := rfl
lemma load_pos (l) : 0 < load l := by
  induction l with
  | nil => exact one_pos
  | cons a l ih => exact mul_pos (mass_pos _) ih

lemma load_perm (h : l.Perm k) : load l = load k := (h.map mass).prod_eq
lemma load_bound {S : ℝ} (h : ∀ a ∈ l, mass a ≤ S) : load l ≤ S^l.length := by
  induction l with
  | nil => simp [load]
  | cons a l ih =>
    rw [load_cons,List.length_cons,pow_succ']
    exact mul_le_mul (h _ List.mem_cons_self) (ih fun _ ha => h _ (List.mem_cons_of_mem _ ha))
      (load_pos _).le ((mass_pos _).le.trans (h _ List.mem_cons_self))

variable (R : Layers L ω) {w : List I}
include R

lemma Layers.mem (ha : a ∈ L.costs w) : ∃ s : State, s.charge ω = a ∧ s.degree ≤ L.size w := by
  rw [R.costs] at ha
  obtain ⟨s,hs,he⟩ := List.mem_map.mp ha
  exact ⟨s,he,(R.walk_bounds w _ _ hs).2.2⟩

lemma Layers.load (hl : l.Subperm (L.costs w)) : load l ≤ (L.size w:ℝ)^l.length := by
  refine load_bound fun _ ha => ?_
  obtain ⟨s,rfl,hs⟩ := R.mem (hl.subset ha)
  exact max_le (Nat.one_le_cast.mpr (L.one_size w)) (Nat.cast_le.mpr hs)

lemma Layers.rest (i : I) (w) : Rapid.load (L.rest (i::w)) = Rapid.load (L.costs w) := by
  rw [Letters.rest,Rapid.load,List.map_map]
  have he : mass ∘ (·+L.right i) = mass := by funext a; simp [mass,R.second,label]
  rw [he]; rfl

lemma Layers.factors (w : List I) (g : I → ℂ) :
    ‖L.coeff g w‖ ≤ Rapid.load (L.rest w)*(w.map fun i => ‖g i‖).prod := by
  induction w with
  | nil => simp [Letters.coeff,Letters.rest,Rapid.load]
  | cons i w ih =>
    rw [Letters.coeff,norm_mul,norm_mul,Complex.norm_natCast,R.rest,Letters.costs,load_cons,List.map_cons,List.prod_cons]
    have he : (L.order w:ℝ) ≤ mass (L.lead w) := by rw [R.lead]; exact le_max_right _ _
    calc
      _ ≤ mass (L.lead w)*‖g i‖*(Rapid.load (L.rest w)*(w.map fun i => ‖g i‖).prod) :=
        mul_le_mul (mul_le_mul_of_nonneg_right he (norm_nonneg _)) ih (norm_nonneg _) (mul_nonneg (mass_pos _).le (norm_nonneg _))
      _ = _ := by ring

omit R in
lemma price_prod {M A : ℝ} (H : L.Budget A M) {g : I → ℂ} (hg : H.Fits g) (w : List I) :
    (w.map fun i => ‖g i‖).prod*M^w.length*Real.exp (2*L.size w) ≤ H.weightOf w := by
  induction w with
  | nil => simp [Letters.Budget.weightOf,Letters.size]
  | cons i w ih =>
    have hm := H.mpos
    have hw := word_nonneg (fun i => norm_nonneg (g i)) w
    have hv := mul_le_mul (hg i) ih (by positivity) (H.nonneg _)
    rw [List.map_cons,List.prod_cons,List.length_cons,pow_succ,Letters.size_cons,Nat.cast_add,mul_add,Real.exp_add,H.wcons]
    convert hv using 1; ring

lemma Layers.budget {M A : ℝ} (H : L.Budget A M) {g : I → ℂ} (hg : H.Fits g) (w : List I) :
    ‖L.coeff g w‖*M^w.length*Real.exp (2*L.size w) ≤ Rapid.load (L.costs w)*H.weightOf w := by
  have hp := H.mpos
  have hu := load_pos (L.rest w)
  calc
    _ ≤ (Rapid.load (L.rest w)*(w.map fun i => ‖g i‖).prod)*M^w.length*Real.exp (2*L.size w) := by
      gcongr; exact R.factors _ _
    _ = Rapid.load (L.rest w)*((w.map fun i => ‖g i‖).prod*M^w.length*Real.exp (2*L.size w)) := by ring
    _ ≤ Rapid.load (L.rest w)*H.weightOf w := mul_le_mul_of_nonneg_left (price_prod H hg _) hu.le
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hu.le (le_max_left _ _)) (H.wpos _)

end Rapid
end Hilbert16.Transfer.Cluster
