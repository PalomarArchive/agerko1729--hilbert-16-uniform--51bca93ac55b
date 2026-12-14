module

public import Hilbert16.Transfer.Freeze.Slow
public import Hilbert16.Transfer.Release.Normal

@[expose] public section

/-! The disk budget survives perturbation of the slow damping
independently of the pole variable. -/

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

def packetHull (P : SmallSlope V F) (a b : ℕ) (x : ℂ × ℂ × Y) :=
  x.1^P.admits.count a * P.admits.packet a b ((x.1,x.2.1),x.2.2)

variable (ht : P.Saturated t) (hk : t ≤ i) (hi : i < r) (hv : P.s ≤ i) (hq : q ≤ i)
include ht hk hi hv hq

lemma Saturated.disk_normal (a b : ℕ) :
    P.DiskBound i t q 2 (fun x => (P.damp x,x.2)) (P.packetHull a b) := by
  intro β m _ A B U p T ord K h hs e he
  let N := P.admits.count a
  have hc := ht.factor_small h hk hi (ht.unitAt h hs.1 hi hq) N
  refine ⟨_,(PoleSmall.const 2).mul hc,?_⟩
  have hp := F.B.pos
  have hw : 0 ≤ P.admits.basePrice N := zero_le_one.trans P.admits.base_one
  have hs' := halo_slow h hs.1.1 hv e
  filter_upwards [(T.halo_annulus ord i e he).eventually (ht.pieceMargin h hs.1 hk hi hq),hs'.2,
    (hs'.1.const_mul_atTop P.R.pos).eventually_ge_atTop 4,
    ht.halo_afford h hv e hs.1 hi he (C := 1024*P.admits.basePrice N/F.A) (by positivity),
    h.band.halo_open i e F.openJ h.subset] with v hm hw ha hb hy
  refine ⟨(analyticAt_const.mul hw.1).cexp.prod analyticAt_snd,fun c hd => ?_⟩
  have hr := P.admits.reserve_disk hm ha hb hd
  have hh := P.admits.packet_hol hr.pos (P.admits.count_ok a) b ((c,P.damp v.2),v.2.2) ⟨hr.mem,hy⟩
  have hu : AnalyticAt ℂ (fun z : ℂ × ℂ × Y => ((z.1,z.2.1),z.2.2)) (c,P.damp v.2,v.2.2) :=
    (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)).prod (analyticAt_snd.comp analyticAt_snd)
  refine ⟨(analyticAt_fst.pow _).mul (hh.comp_of_eq hu rfl),?_⟩
  have he := hr.tail hy (P.admits.count_ok a) b 0
  simp only [Finset.range_zero,Finset.sum_empty,sub_zero,Nat.cast_zero,neg_zero,zero_mul,zero_div,Real.exp_zero,mul_one] at he
  rw [packetHull,norm_mul,norm_pow]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hr.good.one)).trans he

theorem Saturated.freezing_normal [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] (hs : ∀ A ≥ M,P.SafeBook A)
    (a b : ℕ) : L.FreezingOn M bg J i (P.normal t q a b) := by
  refine ht.freezing_disk hk hi hq hs two_pos ?_ (ht.disk_normal hk hi hv hq a b)
  intro z _
  exact Prod.ext (congrArg P.admits.damping (P.E.high_lowerPoint hv P.σ z).symm) rfl

end Hilbert16.Flags.Layout.SmallSlope
