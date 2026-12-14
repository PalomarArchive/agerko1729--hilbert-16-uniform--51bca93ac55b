module

public import Hilbert16.Transfer.Root.Assigned

@[expose] public section

/-! The contour solution satisfies the equation in the Taylor
mesh after a constant rescaling of its state. -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour
variable {e : Bool} {C d κ : ℝ} {v : Site} (h : Admissible e C v)

open Transfer.Sector.Root
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] {p : P} {n : ℕ} {E : Profile n}
  {up : Bool} {U : Mesh (Fin n)} {f : Phase P (Amps n) → ℂ} {R : ℝ} {x : Input P n}

def background (x : Input P n) := (x.1,x.2.1,δ x.2.2)
abbrev locus (F : Source U p f) (e : Bool) (x : Input P n) :=
  F.site e (background x) (q x.2.2) (Q x.2.2)

structure Regular (F : Source U p f) (E : Profile n) (up e : Bool) (C R κ : ℝ) (x : Input P n) : Prop where
  mesh : Assigned E up U
  track : Admissible e C x.2.2
  far : 8 < ‖q x.2.2‖
  param : background x ∈ F.J
  feed : ‖x.2.1‖*widthG E ≤ F.T.span
  size : R ≤ F.D.r
  first : 1 ≤ κ
  last : κ ≤ 2*‖Q x.2.2‖

namespace Regular
variable {F : Source U p f} (H : Regular F E up e C R κ x) {Z : ℝ → ℂ} {a z : ℂ}
include H

lemma paid : (locus F e x).Paid F.budget 4 :=
  ⟨F.ready H.param,by unfold deposit; linarith⟩

lemma point (i : Leg) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hz : ‖z‖ ≤ 1) :
    (locus F e x).Point F.budget κ 4 (walk C x.2.2 up i t) z := by
  have hr := H.track.walk_range (d:=1) up i ht (by simpa using H.far)
  exact ⟨H.paid,⟨by norm_num,hr.1,H.track.end_node.q_ne,H.track.total_pos,hr.2.1,hr.2.2⟩,H.first,H.last,hz⟩

lemma scaled (hz : ‖z‖ ≤ R) : ‖z/(F.D.r:ℂ)‖ ≤ 1 := by
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos F.D.pos,div_le_one F.D.pos]
  exact hz.trans H.size

lemma field (i : Leg) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hz : ‖z‖ ≤ R) :
    (locus F e x).RHS (walk C x.2.2 up i t) (z/(F.D.r:ℂ)) =
      residue f x.1 ((root C E up i).active (x,t)) z/(F.D.r:ℂ) := by
  have he : (F.D.r:ℂ)*(z/(F.D.r:ℂ))=z := mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr F.D.pos.ne')
  have ha := H.mesh.wave H.track i ht x.2.1
  have hb : ‖slow E up x.2.2 x.2.1 (clock x.2.2 (piece C x.2.2 i) (side up t))‖ ≤ F.T.span := by
    rw [side_cast]; exact ((H.track.along i).slow E up _ (Links.Action.side_time up ht)).trans H.feed
  have hh := F.actual (σ:=e) (z:=z/(F.D.r:ℂ)) H.param _ ha hb (by rw [he]; exact (hz.trans H.size).trans F.D.small)
  rw [he] at hh
  exact hh

theorem run (i : Leg) (hs : (G C E up f R).read i (x,a) Z) :
    (locus F e x).Run F.budget κ 4 (walk C x.2.2 up i) (fun t => Z t/(F.D.r:ℂ))
      (pulse C x.2.2 up i) (piece C x.2.2 i).2.1 (40*‖Q x.2.2‖) := by
  refine ⟨fun t ht => H.point i ht (H.scaled (hs.room ⟨t,ht⟩)),(H.track.speed i).le,
    fun t ht => H.track.pulse_le up i ht,?_,fun t ht => H.track.walk_deriv up i ht,?_⟩
  · intro t ht
    change pulse _ _ _ _ _ * ((↑(if U.up then -1 else 1 : ℝ):ℂ) *
      (walk C x.2.2 up i t+δ x.2.2*q x.2.2))=_
    rw [mul_left_comm,H.track.pulse_eq up i ht,H.mesh.direction]
    cases up <;> simp [sign]
  intro t ht
  rw [H.field i ht (hs.room ⟨t,ht⟩)]
  refine ((hs.equation ⟨t,ht⟩).div_const _).congr_deriv ?_
  change (-(piece C x.2.2 i).2.1 * Z t + pulse C x.2.2 up i t *
    residue f x.1 ((root C E up i).active (x,t)) (Z t))/(F.D.r:ℂ) = _
  ring

end Regular
end Hilbert16.Interior.Contour
