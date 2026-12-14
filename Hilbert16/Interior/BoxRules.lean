module

public import Hilbert16.Interior.Kit

@[expose] public section

/-!
# Two fixed rules cover every passage inside a nonvanishing box

The cell must have a regular monotone clock and satisfy the
prepared scalar equation on its open chart. The amplitude
and state restrictions are physical endpoint conditions.
The bin estimate provides the remaining independent margin
inequalities even if the elapsed clock length is unbounded.
-/

namespace Hilbert16.Interior.Box

open Dulac Filter Set Function Assembly
open scoped Topology

noncomputable section

variable {Q : Type} {n : ℕ} (B : Box Q n)

theorem choose {L b δ m : ℝ} (hL : 0 ≤ L) (hb : 0 ≤ b) (hm : 0 < m)
    (hδ : 0 < δ) (h : m*b*charge B.r L < m*Real.exp (-B.r)*δ) :
    ∃ long, |B.weights long L b 1| < δ ∧ |B.weights long L b 2| < δ ∧
      |B.weights long L b 3| < δ ∧ 0 < gap long L := by
  obtain ⟨h₁,h₂,h₃⟩ := Frame.small_gains hb B.nonneg hL hm h
  rcases le_total L 1 with hlow | hhigh
  · refine ⟨false,?_⟩
    simp [weights,abs_of_nonneg (mul_nonneg hL hb),h₁ hlow,hδ,gap]; linarith
  have he := h₂ hhigh
  have hh : 0 < gap true L := by unfold gap; norm_num; linarith
  refine ⟨true,?_⟩
  cases hw : B.weighted
  · have hv := h₃ (by simp [r,hw])
    simp [weights,hw,abs_of_nonneg (mul_nonneg hL hb),hv,hδ,abs_of_nonneg hb,he,hh]
  simp [weights,hw,hδ,abs_of_nonneg hb,he,hh]

variable {P Z : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {B} {E : Domain Q} {K : Set Q} {ρ R : ℝ} (A : B.Kit E K ρ R)
  {D : Frame P} {g : P →L[ℝ] Params Q n}
  {p : P} {V : Plane → Plane} {U : Set Plane} {x y : Plane} {m σ : ℝ}

/-- Unit with a fixed sign and a positive lower bound in physical coordinates. -/
def Unit (B : Box Q n) (D : Frame P) (g : P →L[ℝ] Params Q n)
    (p : P) (U : Set Plane) (m σ : ℝ) : Prop :=
  ∀ q ∈ U, m ≤ σ*B.f ((g p).1,B.X (g p) (D.time p q),D.state p q)

theorem gain_bound (h : D.Regular p V U) (hr : Surface.Runs V U x y)
    (he : B.Relation D g p V U) (hb : 0 ≤ (g p).2.2)
    (hs : |σ| = 1) (hu : B.Unit D g p U m σ) :
    m*B.amount (g p) (D.time p x,D.time p y)*charge B.r (D.length p (x,y)) ≤
      |D.state p y-D.state p x| := by
  apply h.action hr B.start B.r m (g p).2.2 σ hs
  intro q hq
  have hf := mul_le_mul_of_nonneg_right (hu q hq)
    (mul_nonneg (mul_nonneg hb (wave_positive B.start B.r (D.time p q)).le) (h.inc q hq).le)
  rw [he q hq]
  unfold gain
  linarith

theorem Kit.covers (h : D.Regular p V U) (hr : Surface.Runs V U x y)
    (he : B.Relation D g p V U) (hE : (g p).1 ∈ E.U) (hb : 0 ≤ (g p).2.2)
    (hs : |σ| = 1) (hm : 0 < m) (hu : B.Unit D g p U m σ)
    (ha : ‖B.X (g p) (D.time p x)‖ < A.cap) (hc : ‖B.X (g p) (D.time p y)‖ < A.cap)
    (hz : |D.state p x| < A.cap)
    (hbin : |D.state p y-D.state p x| < m*Real.exp (-B.r)*A.cap) :
    ∃ l, D.args (A.rule D g l).coeff (p,x,y) ∈ (A.rule D g l).dom.U := by
  have hh := (gain_bound h hr he hb hs hu).trans_lt hbin
  have hb' : 0 ≤ B.amount (g p) (D.time p x,D.time p y) :=
    mul_nonneg hb (wave_positive ..).le
  obtain ⟨l,h₁,h₂,h₃,h₄⟩ := B.choose (h.positive hr).le hb' hm A.pos hh
  refine ⟨l,(A.mem_domain _ _).mpr ⟨(Model.mem_domain _ A.pos _).mpr ?_,h₃,h₄⟩⟩
  exact ⟨hE,B.amplitudes_bound _ _ _ _ ha hc,h.positive hr,zero_lt_one,
    h₃.trans (A.one.trans_lt (by norm_num)),h₁,h₂,hz⟩

/-- The rules depend on the box data and the clock regime alone. -/
theorem Kit.serves [CompleteSpace Q] (S : Slots (Args Q n) Z) (h : D.Regular p V U)
    (hr : Surface.Runs V U x y) (he : B.Relation D g p V U) (hz : ∀ q ∈ U, |D.state p q| ≤ R)
    (hE : (g p).1 ∈ E.U) (hb : 0 ≤ (g p).2.2) (hs : |σ| = 1) (hm : 0 < m)
    (hu : B.Unit D g p U m σ)
    (ha : ‖B.X (g p) (D.time p x)‖ < A.cap) (hc : ‖B.X (g p) (D.time p y)‖ < A.cap)
    (h₀ : |D.state p x| < A.cap)
    (hbin : |D.state p y-D.state p x| < m*Real.exp (-B.r)*A.cap) :
    ∃ l z, Nonempty (Physical ((A.rule D g l).graph S).rule p V (x,y) z) := by
  obtain ⟨l,hl⟩ := A.covers h hr he hE hb hs hm hu ha hc h₀ hbin
  exact ⟨l,_,(A.rule D g l).physical S h (A.consistent h he hz l) hr hl⟩

end
end Hilbert16.Interior.Box
