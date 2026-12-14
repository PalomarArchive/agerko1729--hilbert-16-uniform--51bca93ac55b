module

public import Hilbert16.Transfer.Relative.Shifted

@[expose] public section

/-! Slope powers are single shifts times functions of the
remaining ordinary and positive arguments. -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace SmallSlope
variable {r i : Fin (n+1)} {V : L.View bg J r} {I : Type*} {M : Cluster.Letters I}
  {F : Cluster.Family M J} (P : SmallSlope V F)
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}
open Cluster (PhaseLimit)
open Cluster.Residue (Grid)
variable {t : Fin (n+1)}


open Moving
variable {q : Fin (n+1)} {a b : ℕ}

open Relative
variable {S : ℂ × Y → ℂ} {G : ℕ → Y → ℂ}

open Gevrey
variable {δ B' d : ℝ}

variable {H : ℕ → Point n Y → ℂ} {C K' : ℝ}


def factorAt (t q : Fin (n+1)) (x : Point n Y) := P.unitAt q x * Complex.exp (P.shift t x.2 - bg t x.2)
def factorOrd (t : Fin (n+1)) (y : Y) := (P.σ/P.ρ:ℝ)*Complex.exp (P.shift t y - bg t y)

lemma factor_plain (hq : q ≤ i) : (P.book i).Plain J (L.proper bg) (P.factorAt t q) (P.factorOrd t) :=
  (P.unit_plain hq).mul (.ord (fun y hy => ((P.shift_hol t y hy).sub (V.analytic t y hy)).cexp))

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
lemma word_power (x : Point n Y) (i : Fin (n+1)) (j : ℕ) (f : Fin (n+1) → ℝ) :
    Catalogue.word i (exponent i ((j:ℝ) • f)) x = Catalogue.word i (exponent i f) x ^ j := by
  rw [View.word_eq,View.word_eq,← Complex.exp_nat_mul]
  simp [smul_eq_mul,mul_assoc,← Finset.mul_sum]

variable {P} (ht : P.Saturated t)
include ht

lemma Saturated.power (hi : L.child t ≤ i) (j : ℕ) {x : Point n Y} (hx : x ∈ L.proper bg) :
    P.slopeAt t q x ^ j = Catalogue.word i (exponent i ((j:ℝ) • L.coeff t)) x * P.factorAt t q x ^ j := by
  rw [word_power,← mul_pow]
  unfold slopeAt spinRate factorAt
  rw [div_eq_mul_inv,inv_eq hx ht.dep hi,Complex.exp_sub,Complex.exp_neg]
  simp only [div_eq_mul_inv]
  ring

def scaled (P : SmallSlope V F) (t q : Fin (n+1)) (H : ℕ → Point n Y → ℂ) (j : ℕ) (x : Point n Y) :=
  H j x * P.slopeAt t q x ^ j

lemma Saturated.shifted {g : ℕ → Y → ℂ} (hi : L.child t ≤ i) (hq : q ≤ i)
    (hh : ∀ j, (P.book i).Plain J (L.proper bg) (H j) (g j)) :
    P.Shifted i (L.coeff t) (P.scaled t q H) (g 0) := by
  intro j
  have ha := (P.factor_plain (t := t) hq).comp (u := fun w => w.1^j) (fun _ _ => analyticAt_fst.pow j)
  refine ⟨_,_,(hh j).mul ha,?_,?_⟩
  · rintro rfl; funext x; simp
  intro x hx
  unfold scaled
  rw [ht.power hi j hx]
  exact mul_left_comm _ _ _

end SmallSlope
end Hilbert16.Flags.Layout
