module

public import Hilbert16.Transfer.Clusters.Words

@[expose] public section

/-! Generator conditions suffice for the cluster estimates for every word. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}

def sector (c z : ℂ) (T : ℝ) (hT : 0 ≤ T) : AddSubmonoid Charge where
  carrier := {u | T*‖value u c‖ ≤ total u c z}
  zero_mem' := by simp [total]
  add_mem' {a b} ha hb := by
    change T*‖value (a+b) c‖ ≤ total (a+b) c z
    rw [value_add,total,value_add,add_mul,Complex.add_re]
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) hT).trans (by rw [mul_add]; exact add_le_add ha hb)

lemma real_sector (c z : ℝ) (hz : 0 ≤ z) {a : Charge} (h : 0 ≤ height c a) : a ∈ sector c z z hz := by
  have he : value a c = (↑(height c a):ℂ) := by
    change value a c = ↑(value a c).re
    simp [value,Complex.mul_re]
  change z * ‖value a c‖ ≤ total a c z
  rw [total,he,Complex.norm_real,Real.norm_of_nonneg h,← Complex.ofReal_mul,Complex.ofReal_re,mul_comm]

namespace Letters
variable (L : Letters I)

structure Generators (S : AddSubmonoid Charge) : Prop where
  damp : L.damp ∈ S
  left : ∀ i, L.left i ∈ S
  right : ∀ i, L.right i ∈ S

namespace Generators
variable {L} {S : AddSubmonoid Charge} (h : L.Generators S)
include h

lemma charge (w : List I) : L.charge w ∈ S := by
  induction w with
  | nil => exact S.zero_mem
  | cons i w ih => exact S.add_mem (h.left i) ih

lemma head (w : List I) : L.lead w ∈ S := S.add_mem (S.nsmul_mem h.damp _) (h.charge w)

theorem costs (w : List I) : ∀ a ∈ L.costs w, a ∈ S := by
  induction w with
  | nil => simpa [Letters.costs,rest] using h.head []
  | cons i w ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact h.head _
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact S.add_mem (ih _ hb) (h.right i)

end Generators

structure Axis (c z : ℂ) (A T : ℝ) : Prop where
  pos : 0 < A
  axis : 0 ≤ T
  small : ‖z‖ ≤ margin A*Real.exp (T*A/4)
  angle : L.Generators (sector c z T axis)
  positive : L.Positive (height c) A

variable {L} {A T : ℝ}

lemma Positive.real {c z : ℝ} (h : L.Positive (height c) A) (hA : 0 < A) (hz : 0 ≤ z) :
    L.Axis c z A z := by
  refine ⟨hA,hz,?_,⟨real_sector _ _ _ h.damp,fun _ => real_sector _ _ _ (h.left _),
    fun _ => real_sector _ _ _ (h.right _)⟩,h⟩
  rw [Complex.norm_real,Real.norm_of_nonneg hz]
  calc
    _ = (4/A)*(z*A/4) := by field_simp
    _ ≤ margin A * Real.exp (z*A/4) := mul_le_mul (le_max_right _ _)
      (by linarith [Real.add_one_le_exp (z*A/4)]) (by positivity) (margin_pos _).le

theorem Axis.cone (h : L.Axis c z A T) (w : List I) : Cone c z A T (L.costs w) := by
  refine ⟨h.pos,h.axis,h.small,h.angle.costs w,fun a k hk => ?_⟩
  obtain ⟨u,hu,hv⟩ := h.positive.spread w a k hk
  exact ⟨u,hu,hv.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))⟩

theorem Axis.kernel (h : L.Axis c z A T) (w : List I) :
    ‖kernel (L.costs w) (c,z)‖ ≤ margin A^w.length/w.length.factorial := by
  have hi := h.cone w
  have he := hi.factorial (d := 0) (fun a ha => (mul_nonneg h.axis (norm_nonneg _)).trans (hi.angle a ha))
  simpa [costs] using he

end Letters
end Hilbert16.Transfer.Cluster

