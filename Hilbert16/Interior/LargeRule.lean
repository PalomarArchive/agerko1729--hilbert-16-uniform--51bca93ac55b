module

public import Hilbert16.Interior.AdditiveCoefficients

@[expose] public section

/-! # Assembly of rule G in a large-action scalar chart -/

namespace Hilbert16.Interior.Additive

open Dulac Filter Set Function Assembly
open scoped Topology

noncomputable section

variable {P Q Z : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {n : ℕ}

variable (D : Frame P) (up : Bool) (g : P →L[ℝ] Box.Params Q n)

def detuning (z : P × Plane) := (g z.1).2.2 / action up (D.t z)

def secure : Frame P where
  region := D.region.restrict (fun z => (1/2:ℝ)^2 - (detuning D up g z)^2) (fun z hz => by
    have hv := (g.analyticAt z.1).comp_of_eq (analyticAt_fst (p := z)) rfl
    have ht := (analytic_action up (D.t z)).comp (D.analytic_t z hz)
    have h : AnalyticAt ℝ (detuning D up g) z :=
      (analyticAt_snd.comp (analyticAt_snd.comp hv)).div ht (Real.exp_pos _).ne'
    exact analyticAt_const.sub (h.fun_pow 2))
  t := D.t
  z := D.z
  analytic_t _ h := D.analytic_t _ h.1
  analytic_z _ h := D.analytic_z _ h.1

theorem safe (w : P × Plane) : w ∈ (secure D up g).region.U ↔
    w ∈ D.region.U ∧ |detuning D up g w| < 1/2 := by
  change (_ ∧ 0 < (1/2:ℝ)^2-(detuning D up g w)^2) ↔ _
  rw [sub_pos,← sq_abs (detuning D up g w),sq_lt_sq₀ (abs_nonneg _) (by norm_num)]

theorem valid_ends {p : P} {x y : Plane} (h : (p,x,y) ∈ (secure D up g).base.U) :
    Valid up ((g p).2.2,D.time p x,D.time p y) := by
  obtain ⟨hx,hy,hl⟩ := ((secure D up g).mem_base _ _).mp h
  refine ⟨hl,?_⟩
  cases up
  · exact ((safe D _ g _).mp hy).2
  exact ((safe D _ g _).mp hx).2

variable {D up g} {B : Box Q n} {E : Domain Q} {K : Set Q} {ρ R : ℝ}
  {p : P} {V : Plane → Plane} {U : Set Plane} {x y : Plane}

theorem regular_secure (h : D.Regular p V U)
    (hs : ∀ u ∈ U, |detuning D up g (p,u)| < 1/2) : (secure D up g).Regular p V U :=
  ⟨h.open_U,fun u hu => (safe ..).mpr ⟨h.sub u hu,hs u hu⟩,h.av,h.inc,h.transverse⟩

structure Kit (B : Box Q n) (E : Domain Q) (K : Set Q) (ρ R : ℝ) where
  G : Envelope B.f K ρ R B.layers
  subset : E.U ⊆ K
  low : ℝ
  width : ℝ
  nonneg : 0 ≤ low
  pos : 0 < width
  small : width ≤ 1/2

variable (A : Kit B E K ρ R)

def Kit.amplitude := cap B.layers A.G.cap

theorem Kit.positive : 0 < A.amplitude := div_pos A.G.pos (Real.exp_pos _)

def Kit.domain := inputBox (n := n) E A.amplitude A.G.cap A.low A.width

variable [CompleteSpace Q]

def Kit.rule (D : Frame P) (up : Bool) (g : P →L[ℝ] Box.Params Q n) :
    (secure D up g).Transfer (Input Q n) where
  coeff v := coeff up B (g v.1,v.2)
  analytic_coeff v hv := (analytic_coeff up B (valid_ends D up g hv)).comp_of_eq
    (((g.analyticAt _).comp analyticAt_fst).prod analyticAt_snd) rfl
  F := (kernel B.layers up).field B.f
  dom := A.domain
  solves w hw := by
    obtain ⟨hK,ha,hc,hz⟩ := (mem_inputBox E A.positive A.G.pos w).mp hw
    exact (solve _ up A.G (corner A.nonneg A.pos.le A.small hc) (A.subset hK) ha.le hz.le).1

def Relation (B : Box Q n) (D : Frame P) (up : Bool) (g : P →L[ℝ] Box.Params Q n)
    (p : P) (V : Plane → Plane) (U : Set Plane) :=
  ∀ u ∈ U, fderiv ℝ (D.state p) u (V u) =
    velocity up B (g p) (D.time p u) (D.state p u) * D.speed p V u

theorem Kit.consistent (h : (secure D up g).Regular p V U) (he : Relation B D up g p V U)
    (hz : ∀ u ∈ U, |D.state p u| ≤ R) : (A.rule D up g).Consistent p V U := by
  intro x y hr ha u hu ht
  let a := D.time p x
  let b := D.time p y
  let s := D.clock p (x,y) u
  let w := coeff up B (g p,a,b)
  have hL : 0 < b-a := h.positive hr
  have hs : a+(b-a)*s = D.time p u := by
    change a+(b-a)*((D.time p u-a)/(b-a)) = _
    rw [mul_div_cancel₀ _ hL.ne']
    ring
  have hi : Valid up ((g p).2.2,a,b) := valid_ends D up g (h.base hr)
  obtain ⟨hK,hh,_,_⟩ := (mem_inputBox E A.positive A.G.pos (w,D.state p x)).mp ha
  have hv : (s,D.state p u) ∈ Strip R := ⟨ht,abs_le.mp (hz _ hu)⟩
  refine ⟨?_,(valid_at _ up A.G (w := w) hi.corner (A.subset hK) hh.le hv).analytic hv⟩
  change (b-a)*fderiv ℝ (D.state p) u (V u) =
    (kernel B.layers up).field B.f (coeff up B (g p,a,b),s,D.state p u) * D.speed p V u
  rw [val_field up B hi,hs,he u hu,mul_assoc]

theorem Kit.serves (S : Slots (Input Q n) Z) (h : D.Regular p V U)
    (hs : ∀ u ∈ U, |detuning D up g (p,u)| < A.width)
    (hr : Surface.Runs V U x y) (he : Relation B D up g p V U)
    (hz : ∀ u ∈ U, |D.state p u| ≤ R) (hE : (g p).1 ∈ E.U)
    (ha : ‖B.X (g p) (D.time p x)‖ < cap B.layers A.amplitude)
    (hb : ‖B.X (g p) (D.time p y)‖ < cap B.layers A.amplitude)
    (h₀ : |D.state p x| < A.G.cap) (hq : A.low < q up (D.time p x,D.time p y)) :
    ∃ z, Nonempty (Physical ((A.rule D up g).graph S).rule p V (x,y) z) := by
  have H := regular_secure h (fun u hu => (hs u hu).trans_le A.small)
  have hi := valid_ends D up g (H.base hr)
  refine ⟨_,(A.rule D up g).physical S H (A.consistent H he hz) hr ?_⟩
  refine (mem_inputBox E A.positive A.G.pos _).mpr ⟨hE,?_,?_,h₀⟩
  · exact correct_bound _ _ hi.corner (B.amplitudes_bound _ _ _ _ ha hb)
  refine (mem_domain _ _ A.pos.le).mpr ⟨hq,hi.lower_lt,?_⟩
  cases up
  · exact hs _ hr.stop
  exact hs _ hr.start

end
end Hilbert16.Interior.Additive
