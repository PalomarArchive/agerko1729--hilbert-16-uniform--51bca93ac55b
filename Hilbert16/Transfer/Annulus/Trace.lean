module

public import Hilbert16.Transfer.Annulus.Damping

@[expose] public section

/-! Applying the annular transport equation to the
three-leg holomorphic contour transfer. -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour.Added
open Transfer.Sector.Annulus (Charge Grid Mesh Basic)
variable {m n : ℕ} {S : Profile m} {E : Profile n} {β : Amplitudes n}
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] {p : P} {U : Assigned S E β}
  {f : Phase (P × Amps m) (Amps n) → ℂ} {R : ℝ} {x : Input (P × Amps m) n}
  {e : Bool} {C κ : ℝ} {v : Site}

structure Regular (F : Source U p f) (e : Bool) (C R κ : ℝ) (x : Input (P × Amps m) n) : Prop where
  track : Admissible e C x.2.2
  deep : Deep U.G C (q x.2.2)
  margin : Margin E β C ‖q x.2.2‖
  param : input x ∈ F.J
  feed : ‖x.1.2‖*widthG S ≤ F.T.span
  active : ‖x.2.1‖*widthH β ≤ F.T.span
  size : R ≤ F.D.r
  first : 1 ≤ κ
  last : κ ≤ 2*‖Q x.2.2‖

namespace Regular
variable {F : Source U p f} (T : Regular F e C R κ x) {Z : ℝ → ℂ} {a z : ℂ}
include T

lemma point (i : Leg) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hz : ‖z‖ ≤ 1) :
    (locus F e x).Point F.budget κ (walk C x.2.2 true i t) z :=
  ⟨within F T.track i ht T.deep,T.first,T.last,hz,F.ready T.param,le_rfl⟩

lemma scaled (hz : ‖z‖ ≤ R) : ‖z/(F.D.r:ℂ)‖ ≤ 1 := by
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos F.D.pos,div_le_one F.D.pos]
  exact hz.trans T.size

lemma field (i : Leg) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hz : ‖z‖ ≤ R) :
    (locus F e x).RHS (walk C x.2.2 true i t) (z/(F.D.r:ℂ)) =
      residue f ((annulus C S E β i).parameter (x,t)) ((annulus C S E β i).active (x,t)) z/(F.D.r:ℂ) := by
  have he : (F.D.r:ℂ)*(z/(F.D.r:ℂ))=z := mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr F.D.pos.ne')
  have hu := layers F T.track i ht
  have hs := ((T.track.along i).slow S true x.1.2 ht).trans T.feed
  have hf := (T.track.fast E β x.2.1 T.margin i ht).trans T.active
  have hh := F.actual (z:=z/(F.D.r:ℂ)) T.param _ hu (split_le hs hf) (by rw [he]; exact (hz.trans T.size).trans F.D.small)
  rw [he,erase_eq] at hh
  exact hh

theorem run (i : Leg) (hs : (H C S E β f R).read i (x,a) Z) :
    (locus F e x).Run F.budget κ (walk C x.2.2 true i) (fun t => Z t/(F.D.r:ℂ))
      (fun t => chargeH x.2.2 (piece C x.2.2 i) t) (6*‖L x.2.2‖) := by
  refine ⟨fun t ht => T.point i ht (T.scaled (hs.room ⟨t,ht⟩)),?_,
    fun t ht => ((T.track.along i).derivatives true ht).1,?_⟩
  · intro t ht; linarith [(T.track.along i).charge_bound ht,T.track.speed_bound i]
  intro t ht
  rw [T.field i ht (hs.room ⟨t,ht⟩)]
  refine ((hs.equation ⟨t,ht⟩).div_const _).congr_deriv ?_
  change (-(0:ℂ)*Z t+chargeH x.2.2 (piece C x.2.2 i) t *
    residue f ((annulus C S E β i).parameter (x,t)) ((annulus C S E β i).active (x,t)) (Z t))/(F.D.r:ℂ) = _
  ring

lemma point_home (out : Bool) (hz : ‖z‖ ≤ 1) :
    (locus F e x).Point F.budget κ (home x.2.2 out) z := by
  obtain ⟨ha,_,_,hb⟩ := T.track.itinerary true
  cases out
  · exact ha ▸ T.point _ ⟨le_rfl,zero_le_one⟩ hz
  exact hb ▸ T.point _ ⟨zero_le_one,le_rfl⟩ hz

end Regular
end Hilbert16.Interior.Contour.Added
