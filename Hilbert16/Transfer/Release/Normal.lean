module

public import Hilbert16.Transfer.Release.Damping

@[expose] public section

/-! Analyticity, growth and concentration of normalized packets. -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace SmallSlope
variable {r i : Fin (n+1)} {V : L.View bg J r} {I : Type*} {M : Cluster.Letters I}
  {F : Cluster.Family M J} (P : SmallSlope V F)
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}
open Cluster (PhaseLimit)
open Cluster.Residue (Grid)
variable {t : Fin (n+1)}

open Moving
variable {q : Fin (n+1)} {a b : ℕ}

open Relative
variable {S : ℂ × Y → ℂ} {G : ℕ → Y → ℂ}

open Gevrey
variable {δ B' d : ℝ}


variable {e C : ℝ} {o : Prop} {g : Y → ℂ}


def normal (t q : Fin (n+1)) (a b : ℕ) := (P.slopeAt t q)^P.admits.count a * P.packetAt t q a b

variable {P} (h : T.Inputs bg J K ord) (hs : P.Prepared A) (hh : P.s ≤ i)
include h hs hh

omit [m.NeBot] h hs hh in
lemma damp_norm (x : β × ℂ) : ‖T.eval ord P.damp x‖ = Real.exp (-P.R.ω*(T.eval ord P.W x).re) := by
  simp [eval,damp,Cluster.Family.Small.damping,Complex.norm_exp,Complex.mul_re]

lemma damp_zero : Tendsto (T.eval ord P.damp) (T.points 0 (T.annulus i)) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [damp_norm,neg_mul]
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ((slow_large h hs hh).const_mul_atTop P.R.pos))

omit hs in
lemma damp_hol : T.AnnularHol ord i P.damp := by
  filter_upwards [P.E.high_joint h hh P.σ] with x hx
  exact (analyticAt_const.mul hx).cexp

variable (ht : P.Saturated t) (hk : t ≤ i) (hi : i < r) (hq : q ≤ i)
include ht hk hi hq
omit hh in
lemma Saturated.slope_tiny : ∀ᶠ x in T.points 0 (T.annulus i),
    T.eval ord (P.slopeAt t q) x ≠ 0 ∧ ‖T.eval ord (P.slopeAt t q) x‖ ≤ 1 := by
  filter_upwards [ht.pieceRegion h hs hk hi hq] with x hx
  exact ⟨fun hz => by simpa [hz] using abs_pos.mp (hx.2.1.trans hx.2.2),hx.1.one⟩

omit h hs in
lemma Saturated.valid_normal [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] (a b : ℕ) : P.Valid i (P.normal t q a b) := by
  intro β m _ A B U p T ord K h hs
  have hu : T.AnnularHol ord i (P.normal t q a b) := by
    filter_upwards [ht.slope_hol h hs.1 hi ((L.child_lt ht.dep).le.trans hk) hq,
      ht.packetHol h hs.1 hk hi hh hq a b] with x hx hz
    exact (hx.pow _).mul hz
  suffices hv : T.PoleSmall i (fun x => ‖T.eval ord (P.normal t q a b) x‖) by
    exact ⟨hu.regular h.band (hi.trans_le (Fin.le_last _)) (hv.growth (.of_forall fun _ => le_rfl)),hu.joint,hv⟩
  refine (ht.packetGrowth h hs.1 hk hi hh hq a b).mono ?_
  filter_upwards [ht.slope_tiny h hs.1 hk hi hq] with x hx
  rw [abs_norm,abs_norm,show T.eval ord (P.normal t q a b) x = T.eval ord (P.slopeAt t q) x^P.admits.count a*T.eval ord (P.packetAt t q a b) x from rfl,norm_mul,norm_pow]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx.2)

omit h hs in
lemma Saturated.converges_normal (he : a=0∧b=0) : P.Converges i (P.normal t q a b) F.zeroth := by
  obtain ⟨rfl,rfl⟩ := he
  intro β m _ A B U p T ord K h hs k h₀ y hy ho
  simp only [normal,P.admits.count_zero,pow_zero,one_mul]
  exact ht.packetLimit h hs.1 hk hi hh hq h₀ hy ho

end SmallSlope
end Hilbert16.Flags.Layout
