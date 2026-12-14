module

public import Hilbert16.Transfer.Layer.Law

@[expose] public section

/-! Analytic fixed point for the two-layer homological equation
with an external forcing. The fixed point is Lipschitz in that forcing. -/

noncomputable section
namespace Hilbert16.Transfer.Layer
open Set Filter Topology ODE
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
open Slow (tube)
variable {p : P} {M N r : ℝ} {f g : Phase P → ℂ} {s a b : ℂ}
open AnalyticSeries

lemma room.zero (hM : 0 ≤ M) : room p r M 0 := fun _ _ =>
  ⟨fun _ => analyticAt_const,fun _ => by simpa using hM⟩

namespace Law

variable {L : Law P}
variable {U V : Phase P → ℂ}

section Step
variable (h : L.Valid p) (hr : r ≤ L.width) (hp : 0 < r) (hu : room p r (L.radius/200) U)
  (hf : room p r L.radius f)
include h hr hp hu hf

lemma picard_bound : room p r (3*L.radius/4) (L.picard U f) := by
  have hv := feed_good h hr hf
  exact (lift_good h hr hp hv (hv.sub hu)).widen (by linarith [L.rpos])

lemma picard_diff (hv : room p r (L.radius/200) V) (hg : room p r L.radius g)
    (hd : room p r M (f-g)) (he : room p r N (U-V)) :
    room p r (M/2+32*N) (L.picard U f-L.picard V g) := by
  have ha := feed_good h hr hf
  have hb := feed_good h hr hg
  have ht := feed_diff h hr hf hg hd
  have hh := ht.sub he
  rw [sub_sub_sub_comm] at hh
  exact (lift_diff h hr hp ha (ha.sub hu) hb (hb.sub hv) ht hh).widen (by linarith [hd.nonneg hp])

end Step

structure Region (L : Law P) (A : Set P) (r : ℝ) : Prop where
  pos : 0 < r
  le : r ≤ L.width
  openA : IsOpen A
  good : ∀ p ∈ A, L.Valid p

namespace Region
variable {A : Set P} (H : L.Region A r) (hU : ∀ p ∈ A, room p r (L.radius/200) U)
include H hU

lemma contracts : Contract (L.picard U) (box A r) L.radius := by
  refine ⟨box_open H.openA r,L.rpos.le,?_,?_⟩
  · intro f hf
    exact room_box.mp (fun p hp => (picard_bound (H.good _ hp) H.le H.pos (hU p hp)
      (room_box.mpr hf p hp)).widen (by linarith [L.rpos]))
  intro f g M hf hg _ hd
  apply room_box.mp
  intro p hp
  have hv : room p r 0 (U-U) := by rw [sub_self]; exact room.zero le_rfl
  simpa using picard_diff (H.good _ hp) H.le H.pos (hU p hp) (room_box.mpr hf p hp)
    (hU p hp) (room_box.mpr hg p hp) (room_box.mpr hd p hp) hv

lemma next_bound (hp : p ∈ A) : room p r L.radius (L.next U) :=
  room_box.mpr (H.contracts hU).good p hp

lemma next_fixed (hp : p ∈ A) (hs : s ∈ tube r) (ht : Good a b) :
    L.next U ((p,s),a,b) = L.picard U (L.next U) ((p,s),a,b) :=
  ((H.contracts hU).fixed ⟨hp,hs,ht⟩).symm

lemma next_small (hp : p ∈ A) : room p r (3*L.radius/4) (L.next U) := by
  have hf := H.next_bound hU hp
  have ht := picard_bound (H.good _ hp) H.le H.pos (hU p hp) hf
  exact fun _ hs => ⟨(hf hs).hol,fun hv => by rw [H.next_fixed hU hp hs hv]; exact (ht hs).bound hv⟩

theorem next_diff (hV : ∀ p ∈ A, room p r (L.radius/200) V)
    (hp : p ∈ A) (he : room p r N (U-V)) :
    room p r (64*N) (L.next U-L.next V) := by
  have hu := H.contracts hU
  have hv := H.contracts hV
  have hi (j : ℕ) : room p r (64*N) (iterate (L.picard U) j-iterate (L.picard V) j) := by
    induction j with
    | zero =>
      rw [iterate,iterate,sub_self]
      exact room.zero (mul_nonneg (by norm_num) (he.nonneg H.pos))
    | succ j ih =>
      exact (picard_diff (H.good _ hp) H.le H.pos (hU p hp) (room_box.mpr (hu.bound j) p hp)
        (hV p hp) (room_box.mpr (hv.bound j) p hp) ih he).widen (by linarith)
  intro s hs
  refine ⟨((H.next_bound hU hp).sub (H.next_bound hV hp) hs).hol,?_⟩
  intro a b ht
  have hx : ((p,s),a,b) ∈ box A r := ⟨hp,hs,ht⟩
  exact le_of_tendsto ((hu.limit hx).sub (hv.limit hx)).norm (.of_forall (fun j => (hi j hs).bound ht))

end Region
end Law
end Hilbert16.Transfer.Layer

