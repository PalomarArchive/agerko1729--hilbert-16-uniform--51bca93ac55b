module

public import Hilbert16.Transfer.Freeze.Spin
public import Hilbert16.Transfer.Rapid.Soft

@[expose] public section

/-! Uniform freezing at the turning rate of both kinds of packets. -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Layout.SmallSlope
open Transfer Moving Cluster.Residue
variable {α β Y : Type} {l : Filter α} {m : Filter β} [m.NeBot] {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p}
  {ord : β × ℂ → Y} {i q t r : Fin (n+1)} {B' δ M η e : ℝ}
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {V : L.View bg J r} {I : Type*} {D : Cluster.Letters I} {F : Cluster.Family D J}
  {P : SmallSlope V F} {H : Point n Y → ℂ}

open Cluster.Rapid Relative
variable {I' : Type*} {D' : Cluster.Letters I'} {F' : Cluster.Family D' J}
  (S : Scheme F' P.R.ω)

lemma feed_rapid [l.NeBot] (hi : P.s ≤ i) (a : ℕ) : P.Feed i P.baseAt (S.BaseDomain 1 a) := by
  let U : Set ℂ := {z | 3*Cluster.Rapid.rate P.R.ω 1 a*‖z‖ < 1/2}
  have hu : U ∈ 𝓝 0 := (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp)
  have h₁ := P.feed_zero (P.base_plain hi (g := fun w => w.1.1) (fun _ _ => analyticAt_fst.comp analyticAt_fst)) hu
  have h₂ := P.feed_zero (P.base_plain hi (g := fun w => w.1.2) (fun _ _ => analyticAt_snd.comp analyticAt_fst))
    (ball_mem_nhds (0:ℂ) one_pos)
  obtain ⟨G,hG,h⟩ := (h₁.prod h₂).prod (P.feed_ord F.openJ i)
  refine ⟨G,hG,?_⟩
  intro β m _ A B U p T ord K ho hs e
  filter_upwards [h T ho hs e] with v hv
  exact ⟨hv.1,mem_ball_zero_iff.mp hv.2.1.2,hv.2.1.1,hv.2.2⟩

variable [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
  (ht : P.Saturated t) (hs : ∀ A ≥ M,P.SafeBook A) (hb : P.Window t B')
  (hl : L.child t ≤ i) (hu : i < t) (hq : q ≤ i)
include ht hs hb hl hu hq

theorem Saturated.freezing_rapidSoft [l.NeBot] (hδ : Room S.speed B' δ t.val)
    (hv : P.s ≤ i) (a : ℕ) : L.FreezingOn M bg J i (P.rapidSoft S t q δ a) :=
  ht.freezing_approx hl F.openJ hs hb hu hq (feed_rapid S hv a) (S.column a) hδ.pos hδ.one

end Hilbert16.Flags.Layout.SmallSlope
