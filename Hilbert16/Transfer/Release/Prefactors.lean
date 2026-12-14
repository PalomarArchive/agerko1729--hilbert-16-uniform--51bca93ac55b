module

public import Hilbert16.Transfer.Release.Packet

@[expose] public section

/-! The signed prefactors at the fast release are analytic
readings of shifts from the same finite catalogue. -/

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


def normalScale (t : Fin (n+1)) (a b : ℕ) (x : Point n Y) :=
  Complex.exp (-((P.R.ω*a:ℝ):ℂ) * (P.D.low r x - P.R.K*P.W x)) *
    P.Q x^b * (P.slopeAt t (P.finalUnit t) x)⁻¹^P.admits.count a

lemma linear_read {z : Fin (n+1) → ℝ} (hz : ∀ j, z j ≠ 0 → j ≤ i) (hg : AnalyticOnNhd ℂ g J) (v : ℝ) :
    (P.book i).Reads J (L.proper bg) (fun x => Complex.exp (v*(∑ j,(z j:ℂ)*x.1 j) + g x.2)) := by
  refine Catalogue.Reads.single (exponent i ((-v) • z)) (H := fun x => Complex.exp (g x.1))
    (fun _ hy => ((hg _ hy).comp analyticAt_fst).cexp) ?_
  intro x _
  rw [word_full (fun j hj => hz _ (fun he => hj (by simp [he]))),← Complex.exp_add]
  simp [Catalogue.args,smul_eq_mul,mul_assoc,← Finset.mul_sum]

lemma height_read (hd : L.dep t) (hi : L.child t ≤ i) : (P.book i).Reads J (L.proper bg) (fun x => x.1 t) := by
  have hw := P.linear_read (z := L.coeff t) (fun _ hj => (L.coeff_le_child hj).trans hi) (V.analytic t) 1
  exact hw.congr (fun x hx => by simp [hx _ hd])

lemma weight_read (a : ℕ) : (P.book (prev r)).Reads J (L.proper bg)
    (fun x => Complex.exp (-((P.R.ω*a:ℝ):ℂ)*(P.D.low r x - P.R.K*P.W x))) := by
  have hw : Through P.vector (prev r) := ⟨P.s,le_prev P.lt,P.vector_head⟩
  let v := a*P.R.K
  have hv := P.linear_read hw.support (g := fun y => (v:ℂ)*P.R.ω*P.E.a y)
    (fun _ hy => analyticAt_const.mul (P.E.analytic _ hy)) v
  refine ((P.lower_read P.D (P.R.ω*a) V.nonzero).mul hv).congr fun x _ => ?_

  rw [P.vector_sum,← Complex.exp_add]
  congr 1; simp only [v,Complex.ofReal_mul]; ring

lemma fast_read [l.NeBot] : (P.book (prev r)).Reads J (L.proper bg) P.Q := by
  have hc := le_prev (L.child_lt V.dep)
  have hp := P.partial_plain P.D P.ρ V.dep le_rfl (le_refl (prev r))
  refine ((Catalogue.Reads.plain hp).mul (P.height_read V.dep hc)).congr fun x hx => ?_
  have hh : x.1 r ≠ 0 := (hx _ V.dep).symm ▸ Complex.exp_ne_zero _
  exact (congrArg (· * x.1 r) (P.D.complete V.dep le_rfl hc _ hh)).trans (div_mul_cancel₀ _ hh)

lemma inverse_read (ht : P.Saturated t) (hc : L.child t ≤ i) (hq : q ≤ i) :
    (P.book i).Reads J (L.proper bg) (fun x => (P.slopeAt t q x)⁻¹) := by
  have ha := (P.unit_plain hq).inv (by simp [P.slow.ne',P.rate.ne'])
  have hg : AnalyticOnNhd ℂ (fun y => Complex.exp (-P.shift t y)) J := fun _ hy => (P.shift_hol _ _ hy).neg.cexp
  refine ((Catalogue.Reads.plain (ha.mul (.ord hg))).mul (P.height_read ht.dep hc)).congr fun x _ => ?_
  simp only [slopeAt,spinRate,inv_inv,div_eq_mul_inv,mul_inv_rev,Complex.exp_neg]
  ring

lemma normalScale_read [l.NeBot] (ht : P.Saturated t) (a b : ℕ) :
    (P.book (prev r)).Reads J (L.proper bg) (P.normalScale t a b) :=
  ((P.weight_read a).mul (P.fast_read.pow b)).mul
    ((P.inverse_read ht (le_prev ((L.child_lt ht.dep).trans ht.lt))
      (le_prev (ht.final_lt.trans (max_lt ht.lt P.lt)))).pow (P.admits.count a))

end SmallSlope
end Hilbert16.Flags.Layout
