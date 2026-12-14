module

public import Hilbert16.Transfer.Clusters.Fractions
public import Hilbert16.Flags.WordSeries

@[expose] public section

/-! Profile variables carry a left charge, a right charge and a
power of the state. Taylor expansion keeps precisely those words
containing a designated fast profile. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}
namespace Letters
variable (L : Letters I) (Q : Set I)

abbrev Active (Q : Set I) := {w : List I // ∃ j ∈ w, j ∈ Q}

def lift : Letters (Active Q) where
  damp := L.damp
  left w := (w.val.map L.left).sum
  right w := (w.val.map L.right).sum
  degree w := (w.val.map L.degree).sum

lemma Generators.raise {S : AddSubmonoid Charge} (h : L.Generators S) : (L.lift Q).Generators S := by
  have ht (f : I → Charge) (hf : ∀ i, f i ∈ S) (w : List I) : (w.map f).sum ∈ S := by
    induction w with
    | nil => exact S.zero_mem
    | cons i w ih => exact S.add_mem (hf i) ih
  exact ⟨h.damp,fun w => ht _ h.left w.val,fun w => ht _ h.right w.val⟩

structure Fast (H : Charge →+ ℝ) (A : ℝ) : Prop where
  damp : 0 ≤ H L.damp
  left : ∀ i, 0 ≤ H (L.left i)
  right : ∀ i, 0 ≤ H (L.right i)
  fast : ∀ i ∈ Q, 2*A ≤ H (L.left i) + H (L.right i)

lemma Fast.raise {H : Charge →+ ℝ} {A : ℝ} (h : L.Fast Q H A) : (L.lift Q).Positive H A := by
  have hg (f : I → Charge) (hf : ∀ i, 0 ≤ H (f i)) (w : List I) :
      0 ≤ H (w.map f).sum ∧ ∀ i ∈ w, H (f i) ≤ H (w.map f).sum := by
    induction w with
    | nil => simp
    | cons j w ih =>
      simp only [List.map_cons,List.sum_cons,map_add]
      refine ⟨add_nonneg (hf j) ih.1,fun i hi => ?_⟩
      rcases List.mem_cons.mp hi with rfl|hi
      · exact le_add_of_nonneg_right ih.1
      exact (ih.2 i hi).trans (le_add_of_nonneg_left (hf j))
  refine ⟨h.damp,fun w => (hg _ h.left w.val).1,fun w => (hg _ h.right w.val).1,fun w => ?_⟩
  obtain ⟨i,hi,hf⟩ := w.property
  exact (h.fast i hf).trans (add_le_add ((hg _ h.left w.val).2 i hi) ((hg _ h.right w.val).2 i hi))

def profiles (g : I → ℂ) (c z t u : ℂ) (i : I) := (Mode.mk g c z : Mode L).letter i t * u^L.degree i

lemma product (g : I → ℂ) (c z t u) (w : List I) :
    (w.map (L.profiles g c z t u)).prod = (w.map g).prod *
      Complex.exp (-value (w.map L.left).sum c*t) * Complex.exp (-value (w.map L.right).sum c*(z-t)) *
      u^(w.map L.degree).sum := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.map_cons,List.sum_cons,List.prod_cons,ih,value_add,neg_add_rev,add_mul,Complex.exp_add,pow_add]
    unfold profiles Mode.letter
    ring

open scoped Classical in
def erase (Q : Set I) (g : I → ℂ) (i : I) := if i ∈ Q then 0 else g i

lemma erase_zero (g : I → ℂ) (w : Active Q) : (w.val.map (erase Q g)).prod = 0 := by
  obtain ⟨i,hi,hg⟩ := w.2
  exact List.prod_eq_zero (List.mem_map.mpr ⟨i,hi,by simp [erase,hg]⟩)

lemma erase_eq (g : I → ℂ) {w : List I} (h : ¬∃ j ∈ w, j ∈ Q) : w.map (erase Q g) = w.map g :=
  List.map_congr_left fun i hi => ite_eq_right (fun he => h ⟨i,hi,he⟩)

theorem active_sum {g : I → ℂ} {v : List I → ℂ} {a b : ℂ}
    (h : HasSum (fun w => v w*(w.map g).prod) a)
    (he : HasSum (fun w => v w*(w.map (erase Q g)).prod) b) :
    HasSum (fun w : Active Q => v w.val*(w.val.map g).prod) (a-b) := by
  let d := fun w => v w*(w.map g).prod - v w*(w.map (erase Q g)).prod
  have hs : HasSum d (a-b) := h.sub he
  let e : Active Q → List I := Subtype.val
  have hi : Function.Injective e := Subtype.val_injective
  have hv : Function.support d ⊆ range e := by
    intro w hw
    by_cases ha : ∃ j ∈ w, j ∈ Q
    · exact ⟨⟨w,ha⟩,rfl⟩
    exact (hw (by simp [d,erase_eq Q g ha])).elim
  have ht := (hi.tsum_eq hv).trans hs.tsum_eq
  have hj : HasSum (d ∘ e) (a-b) := ht ▸ (hs.summable.comp_injective hi).hasSum
  simpa only [Function.comp_def,d,e,erase_zero,mul_zero,sub_zero] using hj

end Letters
end Hilbert16.Transfer.Cluster

