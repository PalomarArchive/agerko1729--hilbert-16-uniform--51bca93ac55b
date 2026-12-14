module

public import Hilbert16.Transfer.Relative.Origin

@[expose] public section

/-! Analytic readings of the exponential damping and the
lower-clock shifts on a saturated flag. -/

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


variable {e C : ℝ} {o : Prop} {g : Y → ℂ}


def damp (x : Point n Y) := P.admits.damping (P.W x)

lemma vector_sum (x : Point n Y) :
    ∑ j,(P.vector j:ℂ)*x.1 j = (P.R.ω:ℂ)*(P.W x-P.E.a x.2) := by
  let f := fun j => (P.vector j:ℂ)*x.1 j
  have hs : ∑ j ∈ insert P.s (Finset.Iio P.s),f j = ∑ j,f j := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro j _ hj
    simp only [Finset.mem_insert,Finset.mem_Iio,not_or] at hj
    simp [f,vector,hj.1,hj.2]
  have hu : ∑ j ∈ Finset.Iio P.s,f j = (P.R.ω:ℂ)*(∑ j ∈ Finset.Iio P.s,(P.E.c j:ℂ)*x.1 j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hh := Finset.mem_Iio.mp hj
    simp [f,vector,hh,hh.ne,mul_assoc]
  change ∑ j,f j = _
  rw [← hs,Finset.sum_insert (by simp),hu]
  simp only [f,vector,ite_true,Complex.ofReal_mul,W,View.Clock.high,View.Clock.low]
  ring

lemma damp_plain (hi : P.s ≤ i) : (P.book i).Plain J (L.proper bg) P.damp (fun _ => 0) := by
  let v : Slot P.vectors i := ⟨.inr false,P.s,hi,P.vector_head⟩
  have hf : AnalyticOnNhd ℂ (fun y => Complex.exp (-(P.R.ω:ℂ)*P.E.a y)) J := fun _ hy =>
    (analyticAt_const.mul (P.E.analytic _ hy)).cexp
  refine ((Catalogue.Plain.coord (V := L.proper bg) (C := P.book i) v).mul (.ord hf)).congr ?_ (by simp)
  intro x _
  change Catalogue.word i (exponent i P.vector) x * _ = _
  have hw : Through P.vector i := ⟨P.s,hi,P.vector_head⟩
  rw [word_full hw.support,← Complex.exp_add,P.vector_sum,damp,Cluster.Family.Small.damping]
  congr 1; ring

lemma lower_read (D : V.Clock) (k : ℝ) (h : i ≠ 0) :
    (P.book (prev i)).Reads J (L.proper bg) (fun x => Complex.exp (-(k:ℂ)*D.low i x)) := by
  refine Catalogue.Reads.single (exponent (prev i) (k • D.c)) (H := fun x => Complex.exp (-(k:ℂ)*D.a x.1))
    (fun _ hy => (analyticAt_const.mul ((D.analytic _ hy).comp analyticAt_fst)).cexp) ?_
  intro x _
  rw [View.word_eq,← Moving.iio_prev h,← Complex.exp_add]
  simp [Catalogue.args,View.Clock.low,mul_add,Finset.mul_sum,mul_assoc]

lemma slow_ne : P.s ≠ 0 := ((Fin.zero_le _).trans_lt (L.child_lt P.dep)).ne'

lemma weighted [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] {W : Point n Y → ℂ} (j : ℕ)
    (h : P.Supports W (prev P.s).isLt (j=0∧o) g) :
    P.Supports (P.slowWeight j * W) P.s.isLt.le (j=0∧o) g := by
  refine Supports.lower P.slow_ne ?_
  by_cases hj : j=0
  · subst j; exact h.congr fun _ _ => by simp [slowWeight]
  have he : P.Produces (P.slowWeight j) (prev P.s).isLt :=
    P.produces_read (P.lower_read P.E (P.R.ω*j) P.slow_ne)
  exact (he.mul h.produces).supports (fun hv => hj hv.1)

end SmallSlope
end Hilbert16.Flags.Layout
