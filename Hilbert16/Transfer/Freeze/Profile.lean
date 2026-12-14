module

public import Hilbert16.Transfer.Freeze.Pole
public import Hilbert16.Transfer.Freeze.Spin

@[expose] public section

/-! Holomorphic representatives on narrower balls avoid every
pole on the meromorphic side of the turn. -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Layout.SmallSlope
open Transfer AnalyticSeries Moving Cluster.Residue
variable {α β Y Y' : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p}
  {ord : β × ℂ → Y} {i q t r : Fin (n+1)} {B' δ M η : ℝ}
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Y'] [NormedSpace ℂ Y']
  {V : L.View bg J r} {I : Type*} {D : Cluster.Letters I} {F : Cluster.Family D J}
  (P : SmallSlope V F) {H : Point n Y → ℂ} {z : Point n Y}

def DiskBound (i t q : Fin (n+1)) (η : ℝ) (S : Point n Y → Y') (φ : ℂ × Y' → ℂ) :=
  ∀ {β : Type} {m : Filter β} [m.NeBot] {A B U p : ℝ} (T : L.Moving m A B U p)
    {ord : β × ℂ → Y} {K : Set Y},T.Inputs bg J K ord → P.SafeBook A → ∀ e ∈ Ioc (0:ℝ) 1,
    ∃ b : β × ℂ → ℝ,T.PoleSmall i b ∧ ∀ᶠ v in T.halo ord i e,AnalyticAt ℂ S v.2 ∧
      ∀ c, ‖c-T.eval ord (P.slopeAt t q) v.1‖ ≤ η*P.slit T ord t (P.unitAt q) v.1 →
        AnalyticAt ℂ φ (c,S v.2) ∧ ‖φ (c,S v.2)‖ ≤ b v.1

variable {P} (ht : P.Saturated t) (hk : t ≤ i) (hi : i < r) (hq : q ≤ i)
include ht hk hi hq

lemma Saturated.disk_profile (hJ : IsOpen J) {S : ℂ × Y → ℂ} {G : ℕ → Y → ℂ} (X : Relative.Profile P.R J S G) :
    P.DiskBound i t q X.η Prod.snd S := by
  intro β m _ A B U p T ord K h hs e he
  refine ⟨_,ht.price_profile h hs.1 hk hi hq X,?_⟩
  filter_upwards [(T.halo_annulus ord i e he).eventually (ht.pieceMargin h hs.1 hk hi hq),
    h.band.halo_open i e hJ h.subset] with v hv hy
  exact ⟨analyticAt_snd,fun _ hd => X.disk hv hd hy⟩

variable [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] {S : Point n Y → Y'} {φ : ℂ × Y' → ℂ}

theorem Saturated.freezing_disk (hs : ∀ A ≥ M,P.SafeBook A) (hη : 0 < η)
    (hS : ∀ z,L.Balanced bg z → S z = S (lowerPoint i z)) (hφ : P.DiskBound i t q η S φ) :
    L.FreezingOn M bg J i (fun z => φ (P.slopeAt t q z,S z)) := by
  obtain ⟨G,hr,hG⟩ := P.lift_plain (P.slope_plain ht ((L.child_lt ht.dep).le.trans hk) hq)
  let W := fun z => φ (G z,S z)
  refine ⟨.holo W,fun _ _ => rfl,?_⟩
  intro A hA β m _ B U p T ord K h
  specialize hs A hA
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with e he N
  let Z := P.slit T ord t (P.unitAt q)
  have hj := hi.trans_le (Fin.le_last _)
  have hd := (PoleSmall.const η⁻¹).mul (ht.slit h hk hi (ht.unitAt h hs.1 hi hq))
  obtain ⟨D,hD,hd⟩ := hd.pressure hj he
  obtain ⟨b,hb,hb'⟩ := hφ T h hs e he
  obtain ⟨C,_,hc⟩ := hb.pressure hj he
  obtain ⟨ha,hg⟩ := hG T h hs e
  have ha' := T.halo_bound (R := fun _ => 1) (ha.and (hg.norm.eventually_le_const (by simp : ‖(0:ℂ)‖ < 1)))
  refine T.freeze_priced (G := W) (C := C) (D := D+3)
    (fun z hz => congrArg φ (Prod.ext (hr z hz) (hS z hz))) (by linarith) ?_ N
  filter_upwards [ha',(T.halo_iff ord i e).mp hb',hc,hd,h.active_balanced i e,T.pressure_pos i e,
    (ht.pieceMargin h hs.1 hk hi hq).filter_mono (T.active_annulus i 0 he)] with x ha hb hc hd hy hp hm
  let X := T.pressure i x
  let u := lowerPoint i (T.point ord x)
  have hX : Real.exp (-X) ≤ Real.exp (-T.re i x) := Real.exp_le_exp.mpr (by
    have h := T.pressure_lower i x
    change _ ≤ X at h
    linarith)
  have hw : Real.exp (-(D*X)) ≤ η*Z x := by
    rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (mul_pos hη (show 0 < Z x from hm.positive)),mul_inv]
    exact (le_abs_self _).trans hd
  have hz (w) (hw' : w ∈ closedBall u (Real.exp (-((D+3)*X)))) :
      AnalyticAt ℂ W w ∧ ‖W w‖ ≤ Real.exp (C*X) := by
    have ht' : dist w u ≤ Real.exp (-T.re i x) := by
      refine (mem_closedBall.mp hw').trans (le_trans ?_ hX)
      exact Real.exp_le_exp.mpr (by nlinarith only [hp.2,hD])
    have he' := (ha.exp_change hp.2 hD hX (mem_closedBall.mp hw')).trans hw
    rw [← hr _ hy] at he'
    obtain ⟨hS,hφ⟩ := hb w ht'
    obtain ⟨hf,hb⟩ := hφ _ he'
    exact ⟨hf.comp_of_eq ((ha.hol _ ht').prod hS) rfl,hb.trans ((le_abs_self _).trans hc)⟩
  exact ⟨fun _ hw => (hz _ hw).1,fun _ hw => (hz _ hw).2⟩

theorem Saturated.freezing_profile (hJ : IsOpen J) (hs : ∀ A ≥ M,P.SafeBook A)
    {S : ℂ × Y → ℂ} {G : ℕ → Y → ℂ} (X : Relative.Profile P.R J S G) :
    L.FreezingOn M bg J i (P.pull t q S) :=
  ht.freezing_disk hk hi hq hs X.pos (fun _ _ => rfl) (ht.disk_profile hk hi hq hJ X)

end Hilbert16.Flags.Layout.SmallSlope
