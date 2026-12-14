module

public import Hilbert16.Transfer.Layer.Equation

@[expose] public section

/-! Geometric decay of consecutive implicit iterates. -/

noncomputable section
namespace Hilbert16.Transfer.Layer
open Set Filter Topology ODE
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
open Slow (tube)
variable {p : P} {M N r : ℝ} {f g : Phase P → ℂ} {s a b : ℂ}
namespace Law

variable {L : Law P}

def stage (L : Law P) : ℕ → Phase P → ℂ
  | 0 => 0
  | j+1 => L.next (L.forcing (L.stage j))

def profile (L : Law P) (j : ℕ) := L.stage (j+1)
def ratio (L : Law P) (p : P) (d : ℝ) := 64*‖L.step p‖/d

structure Budget (L : Law P) (A : Set P) (d : ℝ) : Prop where
  pos : 0 < d
  openA : IsOpen A
  good : ∀ p ∈ A, L.Valid p
  small : ∀ p ∈ A, 200*‖L.step p‖ ≤ d

lemma forcing_good (h : L.Valid p) {d : ℝ} (hd : 0 < d) (hf : room p (r+d) M f) :
    room p r (‖L.step p‖*(M/d)) (L.forcing f) := by
  have hi := hf.speeds hd le_rfl
  intro s hs
  refine ⟨fun ht => ((h.analytic.comp_of_eq (analyticAt_fst.comp analyticAt_fst) rfl).mul ((hi hs).hol ht)),
    fun ht => ?_⟩
  rw [forcing,norm_mul]
  exact mul_le_mul_of_nonneg_left ((hi hs).bound ht) (norm_nonneg _)

lemma forcing_diff (h : L.Valid p) {d : ℝ} (hd : 0 < d) (hf : room p (r+d) M f) (hg : room p (r+d) M g)
    (hu : room p (r+d) N (f-g)) : room p r (‖L.step p‖*(N/d)) (L.forcing f-L.forcing g) := by
  intro s hs
  refine ⟨((forcing_good h hd hf).sub (forcing_good h hd hg) hs).hol,fun ht => ?_⟩
  have hs' := Slow.tube_mono (le_add_of_nonneg_right hd.le) hs
  rw [Pi.sub_apply,forcing,forcing,← mul_sub,← speed_sub ((hf hs').hol ht) ((hg hs').hol ht)]
  exact (forcing_good h hd hu hs).bound ht

namespace Budget
variable {A : Set P} {d : ℝ} (H : L.Budget A d)
include H

lemma region (hr : 0 < r) (hw : r ≤ L.width) : L.Region A r := ⟨hr,hw,H.openA,H.good⟩

lemma forcing (hp : p ∈ A) (hf : room p (r+d) L.radius f) :
    room p r (L.radius/200) (L.forcing f) := by
  apply (forcing_good (H.good _ hp) H.pos hf).widen
  rw [← mul_div_assoc,div_le_div_iff₀ H.pos (by norm_num)]
  nlinarith only [mul_le_mul_of_nonneg_right (H.small _ hp) L.rpos.le]

theorem stages (j : ℕ) (hr : 0 < r) (he : r+(j:ℝ)*d ≤ L.width) :
    ∀ p ∈ A, room p r L.radius (L.stage j) := by
  induction j generalizing r with
  | zero => exact fun _ _ => room.zero L.rpos.le
  | succ j ih =>
    have hd := H.pos
    have hw : r+d+(j:ℝ)*d ≤ L.width := by push_cast at he; linarith
    have hi := ih (add_pos hr hd) hw
    exact fun _ hp => (H.region hr ((le_add_of_nonneg_right (by positivity)).trans he)).next_bound
      (fun p hp => H.forcing hp (hi p hp)) hp

lemma allowed (j : ℕ) (hr : 0 < r) (he : r+((j:ℝ)+1)*d ≤ L.width) :
    ∀ p ∈ A, room p r (L.radius/200) (L.forcing (L.stage j)) :=
  fun _ hp => H.forcing hp (H.stages j (add_pos hr H.pos) (by linarith) _ hp)

theorem diff (j : ℕ) (hr : 0 < r) (he : r+((j:ℝ)+1)*d ≤ L.width) (hp : p ∈ A) :
    room p r (L.ratio p d^j*L.radius) (L.stage (j+1)-L.stage j) := by
  induction j generalizing r with
  | zero =>
    rw [show L.stage 0 = 0 from rfl,sub_zero,pow_zero,one_mul]
    exact H.stages 1 hr (by simpa using he) p hp
  | succ j ih =>
    have hd := H.pos
    have h' := add_pos hr hd
    have he' : r+d+((j:ℝ)+1)*d ≤ L.width := by push_cast at he; linarith
    have hf := H.stages (j+1) h' (by simpa using he') p hp
    have hg := H.stages j h' (by linarith) p hp
    have hs := H.region hr ((le_add_of_nonneg_right (by positivity)).trans he)
    have he'' := hs.next_diff (H.allowed (j+1) hr he) (H.allowed j hr (by linarith)) hp
      (forcing_diff (H.good _ hp) hd hf hg (ih h' he'))
    rw [show 64*(‖L.step p‖*(L.ratio p d^j*L.radius/d))=L.ratio p d^(j+1)*L.radius by
      rw [pow_succ]; unfold ratio; ring] at he''
    exact he''

end Budget
end Law
end Hilbert16.Transfer.Layer

