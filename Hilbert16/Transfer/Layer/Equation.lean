module

public import Hilbert16.Transfer.Layer.Picard

@[expose] public section

/-! The oscillatory equation and the resonant drift equation. -/

noncomputable section
namespace Hilbert16.Transfer.Layer
open Set Filter Topology ODE
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
open Slow (tube)
variable {p : P} {M N r : ℝ} {f g : Phase P → ℂ} {s a b : ℂ}
namespace Law

variable {L : Law P}

variable {U : Phase P → ℂ}

lemma resonant_flow (q t : ℂ) :
    L.resonant f g (flow q ((p,s),a,b) t) = L.resonant f g ((p,s),a,b) := by
  have he : (a*Complex.exp (-q*t))*(b*Complex.exp (q*t)) = a*b := by
    rw [mul_mul_mul_comm,← Complex.exp_add,neg_mul,neg_add_cancel,Complex.exp_zero,mul_one]
  simp only [resonant,flow,he]

section Lift
variable (h : L.Valid p) (hr : r ≤ L.width) (hp : 0 < r) (hf : room p r M f) (hg : room p r N g)
  (hs : s ∈ tube r) (ht : Good a b)
include h hr hp hf hg hs ht

lemma resonant_lie : lie (L.resonant f g) ((p,s),a,b) = 0 := by
  have hv := (resonant_good h hr hp hf hg hs).hol ht
  have hd := along (q := 1) (x := ((p,s),a,b)) (t := 0) (f := L.resonant f g) (by simpa using hv)
  simp only [resonant_flow,Complex.ofReal_zero,flow_zero,one_mul] at hd
  exact hd.unique (hasDerivAt_const _ _)

lemma lift_lie : lie (L.lift f g) ((p,s),a,b) = g ((p,s),a,b) - avg g ((p,s),a,b) := by
  have ha := ((hg hs).inverse.hol ht).differentiableAt
  have hb := ((resonant_good h hr hp hf hg hs).hol ht).differentiableAt
  rw [lie,lift,fderiv_add ha hb,add_apply,← lie,← lie,(hg hs).solve_lie ht,resonant_lie h hr hp hf hg hs ht,add_zero]

lemma lift_avg : avg (L.lift f g) ((p,s),a,b) = L.resonant f g ((p,s),a,b) := by
  have hi := hg hs
  have he : read (L.lift f g) ((p,s),a,b) =
      read (solve g) ((p,s),a,b) + ContinuousMap.const Time (L.resonant f g ((p,s),a,b)) := by
    refine read_congr ((lift_good h hr hp hf hg hs).spin ht) _ fun t => ?_
    rw [ContinuousMap.add_apply,ContinuousMap.const_apply,read_eq (hi.inverse.spin ht),lift,Pi.add_apply,
      ← flow_rotate,resonant_flow]
  have hv := hi.solve_avg ht
  simp only [avg,mean,one_mul] at hv ⊢
  rw [he,map_add,hv,integral_const,zero_add]

end Lift

namespace Region
variable {A : Set P} (H : L.Region A r) (hU : ∀ p ∈ A, room p r (L.radius/200) U)
  (hp : p ∈ A) (hs : s ∈ tube r) (ht : Good a b)
include H hU hp

lemma next_initial (hb : ‖b‖ < 2) : L.next U ((p,0),1,b) = L.input p := by
  rw [H.next_fixed hU hp (Slow.tube_zero H.pos) (.one hb),picard,lift_initial]

include hs ht

lemma next_lie : lie (L.next U) ((p,s),a,b) = L.feed (L.next U) ((p,s),a,b) - U ((p,s),a,b) -
    (avg (L.feed (L.next U)) ((p,s),a,b) - avg U ((p,s),a,b)) := by
  have hv := H.good _ hp
  have hf := feed_good hv H.le (H.next_bound hU hp)
  have hg := hU p hp
  have he : L.next U =ᶠ[𝓝 ((p,s),a,b)] L.picard U (L.next U) :=
    ((box_open H.openA r).eventually_mem ⟨hp,hs,ht⟩).mono fun w hw => H.next_fixed hU hw.1 hw.2.1 hw.2.2
  rw [lie,he.fderiv_eq,← lie,picard,lift_lie hv H.le H.pos hf (hf.sub hg) hs ht]
  rw [avg,mean_sub ((hf hs).spin ht) ((hg hs).spin ht)]
  rfl

lemma next_avg : avg (L.next U) ((p,s),a,b) = L.resonant (L.feed (L.next U)) (L.feed (L.next U)-U) ((p,s),a,b) := by
  have hv := H.good _ hp
  have hh := H.next_bound hU hp
  have hf := feed_good hv H.le hh
  have hg := hU p hp
  have he : read (L.next U) ((p,s),a,b) = read (L.picard U (L.next U)) ((p,s),a,b) := by
    refine read_congr ((hh hs).spin ht) _ fun t => ?_
    rw [read_eq ((picard_bound hv H.le H.pos hg hh hs).spin ht)]
    exact H.next_fixed hU hp hs (ht.rotate t)
  rw [avg,mean,he]
  exact lift_avg hv H.le H.pos hf (hf.sub hg) hs ht

theorem next_speed : avg (speed (L.next U)) ((p,s),a,b) = L.vel p*divided (L.feed (L.next U)) ((p,s),a*b) := by
  have hf := H.next_bound hU hp
  have hg := feed_good (H.good p hp) H.le hf
  rw [← avg_speed (hf hs) ht]
  have he : (fun s => avg (L.next U) ((p,s),a,b)) =ᶠ[𝓝 s]
      (fun s => L.resonant (L.feed (L.next U)) (L.feed (L.next U)-U) ((p,s),a,b)) :=
    ((Slow.tube_open r).eventually_mem hs).mono fun _ hx => H.next_avg hU hp hx ht
  have hd := ((hg.drift_deriv hs ht.both).const_mul (L.vel p)).const_add
    (L.input p-solve (L.feed (L.next U)-U) ((p,0),1,a*b))
  exact (speed_deriv ((hf hs).average.hol ht)).unique (hd.congr_of_eventuallyEq he)

end Region
end Law
end Hilbert16.Transfer.Layer

