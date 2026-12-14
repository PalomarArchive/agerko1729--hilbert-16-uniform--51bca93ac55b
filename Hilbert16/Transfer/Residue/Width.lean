module

public import Hilbert16.Transfer.Residue.Angle

@[expose] public section

/-! Width of the complex slope disc for each individual word. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}

namespace Letters
variable (L : Letters I)

def load (i : I) := |(L.left i).2| + |(L.right i).2| + L.degree i * |L.damp.2|
def mass (w : List I) := 1 + |L.damp.2| + (w.map L.load).sum

lemma load_pos (i : I) : 0 ≤ L.load i := by unfold load; positivity

@[simp] lemma mass_cons (i : I) (w : List I) : L.mass (i::w) = L.load i + L.mass w := by
  simp only [mass,List.map_cons,List.sum_cons]; ring

lemma mass_ge (w : List I) : 1 ≤ L.mass w := by
  induction w with
  | nil => simp [mass]
  | cons i w ih => rw [mass_cons]; linarith [L.load_pos i]

lemma head_load (w : List I) : |(L.charge w).2| + L.order w * |L.damp.2| ≤ L.mass w := by
  induction w with
  | nil => simp [charge,order,mass]
  | cons i w ih =>
    rw [charge_cons,Prod.snd_add,mass_cons,load]
    have ht : (L.order (i::w):ℝ) ≤ (L.order w:ℝ)+L.degree i := by
      exact_mod_cast (show L.order (i::w) ≤ L.order w+L.degree i by rw [order]; omega)
    linarith [mul_le_mul_of_nonneg_right ht (abs_nonneg L.damp.2),abs_add_le (L.left i).2 (L.charge w).2,
      abs_nonneg (L.right i).2]

lemma lead_load (w : List I) : |(L.lead w).2| ≤ L.mass w := by
  change |L.order w • L.damp.2 + (L.charge w).2| ≤ _
  rw [nsmul_eq_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _),add_comm]
  exact L.head_load w

lemma costs_mass (w : List I) : ∀ a ∈ L.costs w, |a.2| ≤ L.mass w := by
  induction w with
  | nil => simpa [costs,rest] using L.lead_load []
  | cons i w ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | hh
    · exact L.lead_load (i::w)
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hh
    rw [mass_cons,Prod.snd_add,load]
    linarith [abs_add_le b.2 (L.right i).2,ih b hb,abs_nonneg (L.left i).2,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) (L.degree i)) (abs_nonneg L.damp.2)]

end Letters

namespace Residue.Grid
variable (R : Grid) (L : Letters I) (w : List I)

def unit := min 1 (R.ω/4)
lemma unit_pos : 0 < R.unit := lt_min zero_lt_one (by have := R.pos; positivity)

def disc := R.unit / L.mass w
lemma disc_pos : 0 < R.disc L w := div_pos R.unit_pos (zero_lt_one.trans_le (L.mass_ge w))
lemma disc_le : R.disc L w ≤ 1 := (div_le_one (zero_lt_one.trans_le (L.mass_ge w))).mpr
  ((min_le_left _ _).trans (L.mass_ge w))

lemma sector_disc (h : L.Generators R.S) (hc : ‖c‖ ≤ R.disc L w) (u) : sector c (L.costs w) u := by
  have hb := ((le_div_iff₀ (zero_lt_one.trans_le (L.mass_ge w))).mp hc).trans (min_le_right _ _)
  exact R.narrow (h.costs w) (L.costs_mass w) (by linarith) u

end Residue.Grid
end Hilbert16.Transfer.Cluster

