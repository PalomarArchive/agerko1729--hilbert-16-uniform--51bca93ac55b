module

public import Hilbert16.Transfer.Layer.Series

@[expose] public section

/-! Width and truncation budgets independent of the largest rate. -/

noncomputable section
namespace Hilbert16.Transfer.Layer
open Set Filter Topology ODE
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
open Slow (tube)
variable {p : P} {M N r : ℝ} {f g : Phase P → ℂ} {s a b : ℂ}
namespace Law

variable {L : Law P}

def cost (L : Law P) := 1600/L.width
def scale (L : Law P) (j : ℕ) (p : P) := L.cost*((j:ℝ)+1)*‖L.step p‖

omit [NormedAddCommGroup P] [NormedSpace ℂ P] in
lemma cost_pos (L : Law P) : 0 < L.cost := div_pos (by norm_num) L.wpos

omit [NormedAddCommGroup P] [NormedSpace ℂ P] in
lemma scale_nonneg (L : Law P) (j : ℕ) (p : P) : 0 ≤ L.scale j p := by
  have := L.cost_pos
  unfold scale
  positivity

structure Order (L : Law P) (p : P) (j : ℕ) : Prop where
  valid : L.Valid p
  core : ∃ A, p ∈ A ∧ L.Region A (L.width/2) ∧
    ∀ p ∈ A, room p (L.width/2) (L.radius/200) (L.forcing (L.stage j))
  first : room p (L.width/2) L.radius (L.stage j)
  diff : room p (L.width/2) (L.scale j p^j*L.radius) (L.profile j - L.stage j)
  next : room p (L.width/2) (L.scale j p^(j+1)*L.radius) (L.profile (j+1) - L.profile j)

theorem order (h : ∀ᶠ x in 𝓝 p, L.Valid x) {j : ℕ} (hk : L.scale j p ≤ 1) : L.Order p j := by
  have hv := h.self_of_nhds
  let d := L.width/(4*((j:ℝ)+1))
  have hw := L.wpos
  have hd : 0 < d := by unfold d; positivity
  have he : L.scale j p*d = 400*‖L.step p‖ := by unfold scale cost d; field_simp; ring
  have ha : 200*‖L.step p‖ < d := by linarith [mul_le_of_le_one_left hd.le hk]
  have heq : L.ratio p d ≤ L.scale j p := by
    rw [ratio,div_le_iff₀ hd,he]; linarith [norm_nonneg (L.step p)]
  have hr : 0 ≤ L.ratio p d := by unfold ratio; positivity
  have ht := (hv.analytic.continuousAt.norm.const_mul 200).eventually_lt continuousAt_const ha
  obtain ⟨A,hA,ho,hp⟩ := _root_.mem_nhds_iff.mp (h.and ht)
  have H : L.Budget A d := ⟨hd,ho,fun _ hu => (hA hu).1,fun _ hu => (hA hu).2.le⟩
  have hh := half_pos hw
  have ht' : ((j:ℝ)+1)*d = L.width/4 := by unfold d; field_simp
  have hi : L.width/2+((j:ℝ)+1)*d ≤ L.width := by linarith
  have hi' : L.width/2+(((j+1:ℕ):ℝ)+1)*d ≤ L.width := by
    push_cast
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hd.le]
  refine ⟨hv,⟨A,hp,H.region hh (half_le_self hw.le),H.allowed j hh hi⟩,H.stages j hh (by linarith) _ hp,?_,?_⟩
  · exact (H.diff j hh hi hp).widen (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr heq _) L.rpos.le)
  exact (H.diff (j+1) hh hi' hp).widen (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr heq _) L.rpos.le)

namespace Order
variable {j : ℕ} (h : L.Order p j)
include h

lemma small : room p (L.width/2) (3*L.radius/4) (L.profile j) := by
  obtain ⟨A,hp,H,hu⟩ := h.core
  exact H.next_small hu hp

lemma bound : room p (L.width/2) L.radius (L.profile j) :=
  h.small.widen (by linarith [L.rpos])

lemma initial (hb : ‖b‖ < 2) : L.profile j ((p,0),1,b) = L.input p := by
  obtain ⟨A,hp,H,hu⟩ := h.core
  exact H.next_initial hu hp hb

lemma lie_eq (hs : s ∈ tube (L.width/2)) (ht : Good a b) :
    lie (L.profile j) ((p,s),a,b) =
      L.feed (L.profile j) ((p,s),a,b) - avg (L.feed (L.profile j)) ((p,s),a,b) -
      L.step p*(speed (L.stage j) ((p,s),a,b) - avg (speed (L.stage j)) ((p,s),a,b)) := by
  obtain ⟨A,hp,H,hu⟩ := h.core
  have hi := H.next_lie hu hp hs ht
  have he : read (L.forcing (L.stage j)) ((p,s),a,b) = L.step p • read (speed (L.stage j)) ((p,s),a,b) := by
    refine read_congr ((hu _ hp hs).spin ht) _ fun t => ?_
    rw [ContinuousMap.smul_apply,read_eq (fun u => speed_hol ((h.first hs).spin ht u))]
    rfl
  have hv : avg (L.forcing (L.stage j)) ((p,s),a,b) = L.step p*avg (speed (L.stage j)) ((p,s),a,b) := by
    simp [avg,mean,he,smul_eq_mul]
  rw [hv] at hi
  change lie (L.profile j) _ = L.feed (L.profile j) _ - L.step p*speed (L.stage j) _ -
    (avg (L.feed (L.profile j)) _ - _) at hi
  rw [hi]
  ring

lemma drift_eq (hs : s ∈ tube (L.width/2)) (ht : Good a b) :
    avg (speed (L.profile j)) ((p,s),a,b) = L.vel p*divided (L.feed (L.profile j)) ((p,s),a*b) := by
  obtain ⟨A,hp,H,hu⟩ := h.core
  exact H.next_speed hu hp hs ht

end Order
end Law
end Hilbert16.Transfer.Layer

