module

public import Hilbert16.Interior.ContourLeg
public import Hilbert16.Interior.ContourReal
public import Hilbert16.Interior.ContourLayer

@[expose] public section

/-! # Real time marks and cut lengths on the three segments -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour

def realSite (v : Additive.Params) : Site := (Additive.lower v,Links.Action.length v,Additive.delta v)
def fraction (C : ℝ) (v : Additive.Params) := C*Real.log (Links.Action.length v)/Links.Action.length v
def delta (a : ℝ) : Leg → ℝ
  | .middle => 1-2*a
  | _ => a

def before (a : ℝ) (up : Bool) : Leg → ℝ
  | .first => if up then 0 else 1-a
  | .middle => a
  | .last => if up then 1-a else 0

def mark (a : ℝ) (up : Bool) (i : Leg) (t : ℝ) := before a up i+delta a i*t

theorem start_marks (a up) : mark a up (initial up) 0 = 0 ∧ mark a up (initial up) 1 = a ∧
    mark a up .middle 0 = a ∧ mark a up .middle 1 = 1-a ∧
    mark a up (initial (!up)) 0 = 1-a ∧ mark a up (initial (!up)) 1 = 1 := by
  cases up <;> simp [mark,before,delta,initial] <;> ring

theorem range_mark {a t : ℝ} (ha : 0 ≤ a) (hu : 2*a ≤ 1) (up i) (ht : t ∈ Icc (0:ℝ) 1) :
    mark a up i t ∈ Icc (0:ℝ) 1 := by
  have hp : 0 ≤ delta a i := by cases i <;> simp [delta,ha,hu]
  have hb : 0 ≤ before a up i ∧ before a up i+delta a i ≤ 1 := by
    cases i <;> cases up <;> simp only [before,delta,Bool.false_eq_true,↓reduceIte] <;> constructor <;> linarith
  exact ⟨add_nonneg hb.1 (mul_nonneg hp ht.1),
    (add_le_add_right (mul_le_of_le_one_right hp ht.2) _).trans hb.2⟩

theorem reflected (a t up i) : Interior.side up (mark a up i t) = mark a true i (Interior.side up t) := by
  cases up
  · cases i <;> simp only [Interior.side,mark,before,delta,Bool.false_eq_true,↓reduceIte] <;> ring
  rfl

variable {C : ℝ} {v : Additive.Params} {e : Bool} (h : Admissible e C (realSite v))
include h
namespace Admissible

theorem length_real : 0 < Links.Action.length v := h.length_pos

theorem pivot_real : pivot C (realSite v) = ↑(Links.Action.length v * fraction C v) := by
  change ↑C * Complex.log (↑(Links.Action.length v)) = _
  rw [fraction,mul_div_cancel₀ _ h.length_real.ne',Complex.ofReal_mul,Complex.ofReal_log h.length_real.le]

theorem fraction_real : 0 ≤ fraction C v ∧ 2*fraction C v ≤ 1 := by
  have he := h.reach
  have hk := h.depth
  rw [h.pivot_real,Complex.ofReal_re] at he hk
  change 100*(_*_) < Links.Action.length v at hk
  have hp : 0 < fraction C v := pos_of_mul_pos_right he h.length_real.le
  exact ⟨hp.le,le_of_mul_le_mul_left (by linarith) h.length_real⟩

theorem speed_real (i) : (piece C (realSite v) i).2.1 = ↑(Links.Action.length v * delta (fraction C v) i) := by
  cases i
  · exact h.pivot_real
  · change strip _ _ = _
    rw [strip,h.pivot_real]
    simp only [delta,L,realSite]
    push_cast
    ring
  exact h.pivot_real

theorem start_real (i) : (piece C (realSite v) i).1 = ↑(Links.Action.length v * before (fraction C v) true i) := by
  cases i
  · simp [piece,before]
  · exact h.pivot_real
  change pivot _ _ + strip _ _ = _
  rw [strip,h.pivot_real]
  simp only [before,↓reduceIte,L,realSite]
  push_cast
  ring

theorem dist_real (up left : Bool) (i) (t : ℝ) :
    distTo (piece C (realSite v) i) left (side up (↑t)) =
      ↑(Links.Action.length v * Interior.side left (Interior.side up (mark (fraction C v) up i t))) := by
  have he : distTo (piece C (realSite v) i) true (side up (↑t)) =
      ↑(Links.Action.length v * Interior.side up (mark (fraction C v) up i t)) := by
    rw [reflected]
    change (piece C (realSite v) i).1 + side up (↑t)*(piece C (realSite v) i).2.1 = _
    rw [side_real,h.speed_real,h.start_real]
    simp only [mark,Interior.side,Complex.ofReal_mul,Complex.ofReal_add]
    ring
  cases left
  · have hl := (h.along i).split (side up (↑t))
    rw [he] at hl
    change _ = (↑(Links.Action.length v * (1-Interior.side up (mark (fraction C v) up i t))):ℂ)
    change _ = (↑(Links.Action.length v):ℂ) at hl
    push_cast at hl ⊢
    linear_combination hl
  exact he

theorem clock_real (up : Bool) (i) (t : ℝ) :
    clock (realSite v) (piece C (realSite v) i) (side up (↑t)) =
      ↑(Additive.lower v + Links.Action.length v * Interior.side up (mark (fraction C v) up i t)) := by
  rw [clock,h.dist_real,Complex.ofReal_add]
  rfl

end Admissible
end Hilbert16.Interior.Contour
