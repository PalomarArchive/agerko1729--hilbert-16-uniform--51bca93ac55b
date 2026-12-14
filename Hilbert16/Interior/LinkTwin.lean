module

public import Hilbert16.Interior.LinkDCases

@[expose] public section

/-! # The two-clock annulus as an affine cluster profile -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Interior.Links.Twin
open Dulac TwoClock
variable {m n : ℕ} (D : Cone m n)

abbrev Ix (m n : ℕ) := Fin m ⊕ Fin n
abbrev Point (Q : Type) (m n : ℕ) := TwoClock.Input Q m n × ℝ

structure Units where
  s : ℝ
  pos : 0 < s
  pure : Bridge.pure D
  slow : ∀ i, Bridge.rational (D.slow.β i/s)
  fast : ∀ i, Bridge.rational (D.fast.α i) ∧ Bridge.rational (D.fast.β i/s)
  A : ℝ
  positive : 0 < A
  floor : ∀ i, 4*A ≤ D.minimum i

theorem units (h : Bridge.pure D) (hl : Bridge.lattice D) : Nonempty (Units D) := by
  obtain ⟨s,hs,h₀,h₁⟩ := hl
  have hx : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, t < D.minimum i :=
    eventually_all.mpr fun i => eventually_lt_nhds (D.positive i)
  obtain ⟨t,ht,hp⟩ := ((hx.filter_mono nhdsWithin_le_nhds).and
    (show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin)).exists
  exact ⟨⟨s,hs,h,h₀,h₁,t/4,by positivity,fun i => by linarith [ht i]⟩⟩

variable {D} (U : Units D)

def profile : Dual.Profile (Ix m n) where
  live := range Sum.inr
  damp := 0
  left := Sum.elim D.slow.left D.fast.left
  ω := Sum.elim (fun i => (0,D.slow.β i/U.s)) (fun i => (D.fast.α i,D.fast.β i/U.s))

def Enough (d : ℝ) := ∀ i, D.minimum i ≤ Dual.rate ((profile U).ω (.inr i)) d

theorem principal {d : ℝ} (hp : 0 < d) (h : Enough U d) : Dual.Principal (profile U) d U.A := by
  refine ⟨fun e => (e rfl).elim,?_,?_⟩
  · rintro (i|i)
    · exact add_pos_of_nonneg_of_pos le_rfl (mul_pos (div_pos (U.pure i).2 U.pos) hp)
    exact (D.positive i).trans_le (h i)
  rintro _ ⟨i,rfl⟩
  exact (U.floor i).trans (h i)

theorem first (h : Enough U 0) (i : Fin n) : D.minimum i ≤ D.fast.α i := by
  simpa [Dual.rate,profile] using h i

theorem origin (h : Enough U 0) : Dual.Origin (profile U) U.A := by
  have hz : Bridge.rational 0 := ⟨0,by norm_num⟩
  refine ⟨⟨hz,hz,le_rfl,fun _ => le_rfl⟩,?_,?_⟩
  · rintro (i|i)
    · exact ⟨hz,U.slow i,le_rfl,fun _ => (div_pos (U.pure i).2 U.pos).le⟩
    have hi := (D.positive i).trans_le (first U h i)
    exact ⟨(U.fast i).1,(U.fast i).2,hi.le,fun e => (hi.ne' e).elim⟩
  rintro _ ⟨i,rfl⟩
  exact (U.floor i).trans (first U h i)

theorem speed {k : ℕ} (T : Rates k) (x : Plane) (hp : x.1 ≠ 0) (i : Fin k) :
    Dual.rate (T.α i,T.β i/U.s) (U.s*x.2/x.1)*x.1 = T.speed x i := by
  unfold Dual.rate Rates.speed
  field_simp [U.pos.ne']

theorem limits {α : Type} {l : Filter α} [l.NeBot] {y : α → Plane} {d : ℝ}
    (h : ∀ᶠ i in l, y i ∈ D.region.U) (hd : Tendsto (fun i => U.s*(y i).2/(y i).1) l (𝓝 d)) :
    Enough U d := by
  intro j
  have hc : Continuous (Dual.rate ((profile U).ω (.inr j))) := continuous_const.add (continuous_const.mul continuous_id)
  refine ge_of_tendsto (hc.continuousAt.tendsto.comp hd) ?_
  filter_upwards [h] with i hi
  obtain ⟨ha,_,_,_,he⟩ := (D.mem_region _).mp hi
  refine le_of_mul_le_mul_right ?_ ha
  exact (he j).le.trans_eq (speed U D.fast _ ha.ne' j).symm

end Hilbert16.Interior.Links.Twin
