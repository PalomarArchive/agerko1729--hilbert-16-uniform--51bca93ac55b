module

public import Hilbert16.Reexpansion.Slices

@[expose] public section

/-! Separating free outputs and transporting normalized limits. -/

noncomputable section
open Filter Function Set Metric Topology
namespace Hilbert16.Reexpansion
open Elimination Box Box.Axis
variable {D : Box} {L : HitFloor} {q : ℕ × ℕ → D.X × D.Y}

theorem Sample.weighted {u f : ℕ → D.Scalar} {v w : ℕ × D.Y → ℝ} {c : ℝ} {k : ℕ}
    (hs : Sample D L u v) (hf : Sample D L f w) (hw : (sliced D L).Visible w)
    (hq : (lifts L).Negligible (fun p => q p - D.atHit p.2))
    (ht : Tendsto (fun t => v t / w t ^ k) D.slices (𝓝 c)) :
    ∀ᶠ n in atTop, Tendsto (fun t => u n (moved D q (n,t)) / f n (moved D q (n,t)) ^ k)
      D.slices (𝓝 c) := by
  filter_upwards [hs.divided hq hw k,hf.relative hq hw] with n hn hr
  have h₁ := hn.self_of_nhds.add ht
  have h₂ := hr.self_of_nhds.pow k
  rw [one_pow] at h₂
  have h₃ := h₁.div h₂ one_ne_zero
  rw [zero_add,div_one] at h₃
  refine h₃.congr' ?_
  filter_upwards [hw.nonzero] with t hu
  dsimp
  rw [← add_div,sub_add_cancel,div_pow,div_div_div_cancel_right₀ (pow_ne_zero _ hu)]

variable {B : Box} {F : B.Scalar} {A : B.Axis} {m : ℕ} {C : A.Contacts F m}

namespace Family
variable (T : Family C D)

def parameter := fun n y => (T.forward n y).1.2
def height := fun n y => (T.forward n y).2
def mass := fun n y => C.H (T.forward n y).1
def numerator := fun n y => F (A.put (C.chart.restore (T.forward n y)))

/-- Independence is required only on a power neighbourhood
in the free variables, but an ordinary neighbourhood of
fixed radius for the chosen depth. -/
def Independent : Prop :=
  ∃ N : ℕ, ∃ φ : ℕ → D.X → B.X, ∀ᶠ p in depths D.slices,
    ∀ x ∈ closedBall (D.x p.2.1) (T.floor.r p.2.1 ^ N), (T.forward p.1 (x,p.2.2)).1.1 = φ p.1 x

variable {T} {n : ℕ} {H : Correction D} {R : Calibrated C H.box}

theorem Matches.point (h : T.Matches n q H R) (t : ℕ × D.Y) : H.box.slice t = moved D q (n,t) := by
  change ((H.q t.1).1,t.2) = ((q (n,t.1)).1,t.2)
  rw [h.1]

theorem Matches.input (h : T.Matches n q H R) (t : ℕ × D.Y) :
    R.inputs t = T.forward n (moved D q (n,t)) := by
  rw [Calibrated.inputs,comp_apply,h.point,h.2.2.1]

theorem Independent.fixed (h : T.Independent) (hq : T.L.Negligible (fun p => q p - T.init p)) :
    ∀ᶠ n in atTop, ∀ (H : Correction D) (R : Calibrated C H.box), T.Matches n q H R →
      ∀ᶠ t in D.slices, (R.inputs t).1.1 = B.x (R.σ t.1) := by
  obtain ⟨N,φ,hi⟩ := h
  have he := hi.and (free_shift hq N)
  filter_upwards [(at_depth D.slices).mp he] with n hn H R h
  have hh : ∀ᶠ t in D.slices, (R.inputs t).1.1 = φ n (H.q t.1).1 := by
    filter_upwards [hn] with t ht
    rw [h.input,h.1]
    exact ht.1 _ (by rw [mem_closedBall,dist_eq_norm]; exact ht.2)
  have ha := (tendsto_id.prodMk H.ordinary).eventually hh
  have ho : ∀ᶠ i in atTop, φ n (H.q i).1 = B.x (R.σ i) := by
    filter_upwards [ha,R.hit] with i ha hi
    exact ha.symm.trans (congrArg (fun v => v.1.1) hi)
  exact (hh.and (tendsto_fst.eventually ho)).mono fun _ ht => ht.1.trans ht.2

end Family
end Hilbert16.Reexpansion
