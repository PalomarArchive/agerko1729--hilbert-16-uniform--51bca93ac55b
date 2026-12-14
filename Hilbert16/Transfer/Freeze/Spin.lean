module

public import Hilbert16.Transfer.Freeze.Plain
public import Hilbert16.Transfer.Relative.Window
public import Hilbert16.Transfer.Freeze.Radius

@[expose] public section

/-! The ambient slope lift retains the same window bound as the
unperturbed slope, including below the turning rate. -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Layout.SmallSlope
open Transfer Generated
variable {α β Y Y' : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p}
  {ord : β × ℂ → Y} {i q t r : Fin (n+1)} {B' δ M : ℝ}
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Y'] [NormedSpace ℂ Y']
  {V : L.View bg J r} {I : Type*} {D : Cluster.Letters I} {F : Cluster.Family D J}
  (P : SmallSlope V F) {H : Point n Y → ℂ} {z : Point n Y}

def Feed (i : Fin (n+1)) (S : Point n Y → Y') (J' : Set Y') := ∃ G : Point n Y → Y',
  (∀ z,L.Balanced bg z → S z = G (lowerPoint i z)) ∧
  ∀ {β : Type} {m : Filter β} [m.NeBot] {A B U p : ℝ} (T : L.Moving m A B U p)
    {ord : β × ℂ → Y} {K : Set Y},T.Inputs bg J K ord → P.SafeBook A → ∀ e : ℝ,
    ∀ᶠ v in T.halo ord i e,AnalyticAt ℂ G v.2 ∧ G v.2 ∈ J'

lemma feed_ord (hj : IsOpen J) (i) : P.Feed i Prod.snd J :=
  ⟨Prod.snd,fun _ _ => rfl,fun _ _ _ h _ e =>
    (h.band.halo_open i e hj h.subset).mono fun _ hv => ⟨analyticAt_snd,hv⟩⟩

lemma feed_zero (hs : (P.book i).Plain J (L.proper bg) H (fun _ => 0)) {U : Set ℂ} (hu : U ∈ 𝓝 0) :
    P.Feed i H U := by
  obtain ⟨G,hg,hh⟩ := P.lift_plain hs
  refine ⟨G,hg,?_⟩
  intro β m _ A B U p T ord K h hs e
  exact (hh T h hs e).1.and ((hh T h hs e).2.eventually hu)

def ambientSpin (t : Fin (n+1)) (G : Point n Y → ℂ) (z : Point n Y) :=
  G z*Complex.exp (P.shift t z.2)/L.depScale bg t z

variable {P} {S : Point n Y → Y'} {J' : Set Y'}

lemma Feed.prod {Y'' : Type} [NormedAddCommGroup Y''] [NormedSpace ℂ Y'']
    {S' : Point n Y → Y''} {K' : Set Y''} (h : P.Feed i S J') (h' : P.Feed i S' K') :
    P.Feed i (fun z => (S z,S' z)) (J' ×ˢ K') := by
  obtain ⟨G,hG,h⟩ := h
  obtain ⟨G',hG',h'⟩ := h'
  refine ⟨fun z => (G z,G' z),fun z hz => Prod.ext (hG _ hz) (hG' _ hz),?_⟩
  intro β m _ A B U p T ord K ho hs e
  filter_upwards [h T ho hs e,h' T ho hs e] with v hv hv'
  exact ⟨hv.1.prod hv'.1,hv.2,hv'.2⟩

variable (ht : P.Saturated t) (hl : L.child t ≤ i) (hH : P.Lift i (P.unitAt q) H (P.σ/P.ρ:ℝ))
include ht hl hH

lemma Saturated.spin_reads (hz : L.Balanced bg z) :
    P.slopeAt t q z = P.ambientSpin t H (lowerPoint i z) := by
  rw [ambientSpin,← hH.1 z hz,hz.depScale ht.dep hl]
  rfl

lemma Saturated.halo_window [m.NeBot] (hJ : IsOpen J) (hb : P.Window t B')
    (h : T.Inputs bg J K ord) (hs : P.SafeBook A) (e : ℝ) :
    ∀ᶠ v in T.halo ord i e,AnalyticAt ℂ (P.ambientSpin t H) v.2 ∧ ‖P.ambientSpin t H v.2‖*‖T.Z t v.1‖ ≤ B' := by
  obtain ⟨ha,hu⟩ := hH.2 T h hs e
  have he := h.scale_ratio i e ht.dep hl (V.analytic _)
  have hi := (hu.div he one_ne_zero).norm
  have hp := div_pos P.slow P.rate
  rw [div_one,Complex.norm_real,Real.norm_of_nonneg hp.le] at hi
  filter_upwards [ha,hi.eventually_le_const (show P.σ/P.ρ < 2*(P.σ/P.ρ) by linarith),
    h.band.halo_open i e hJ h.subset] with v ha hv hy
  refine ⟨(ha.mul ((P.shift_hol _ _ hy).comp_of_eq analyticAt_snd rfl).cexp).div
    (affine_analytic (V.analytic _ _ hy)).cexp (Complex.exp_ne_zero _),?_⟩
  rw [ambientSpin,norm_div,norm_mul,Complex.norm_exp]
  simp only [Pi.div_apply,norm_div,norm_mul,div_div_eq_mul_div] at hv
  calc
    _ = (‖H v.2‖ * ‖T.Z t v.1‖ / ‖L.depScale bg t v.2‖) * Real.exp (P.shift t v.2.2).re := by ring
    _ ≤ B' := (mul_le_mul_of_nonneg_right hv (Real.exp_pos _).le).trans (hb.2 _ hy)

omit hH
variable [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]

theorem Saturated.freezing_approx (hJ : IsOpen J) (hs : ∀ A ≥ M,P.SafeBook A) (hb : P.Window t B')
    (hu : i < t) (hq : q ≤ i) (hS : P.Feed i S J') {G : ℕ → Y' → ℂ} (X : Relative.Column J' G)
    (hδ : 0 < δ) (hd : X.K*B'*δ ≤ 1/4) :
    L.FreezingOn M bg J i (fun z => Relative.approx (δ*‖z.1 t‖) G (P.slopeAt t q z,S z)) := by
  obtain ⟨H,hH⟩ := P.lift_plain (P.unit_plain hq)
  obtain ⟨S',hr,hS⟩ := hS
  let W := fun j x => Relative.jets G j (P.ambientSpin t H x,S' x)
  refine FreezingOn.gated (W := W) (hs M le_rfl).1.1.1 ht.dep hu hl (V.analytic t) hδ
    (mul_nonneg X.base hb.1.le) hd X.pref ?_ ?_
  · intro z hz
    unfold Gevrey.realize depRadius W
    rw [hz.depScale ht.dep hl,← ht.spin_reads hl hH hz,← hr _ hz];rfl
  intro β m _ A B U p T ord K hA h
  refine .of_forall fun e => ?_
  filter_upwards [ht.halo_window hl hH hJ hb h (hs A hA) e,hS T h (hs A hA) e] with v hv hy j
  exact ⟨((X.hol j _ hy.2).comp_of_eq hy.1 rfl).mul (hv.1.pow _),
    X.bound_at hv.2 hy.2 (norm_pos_iff.mpr (Complex.exp_ne_zero _)) j⟩

omit ht hl

theorem Saturated.freezing_smooth (ht : P.Saturated t) (hs : ∀ A ≥ M,P.SafeBook A) (hb : P.Window t B')
    (hl : L.child t ≤ i) (hu : i < t) (hq : q ≤ i) {G : ℕ → Y → ℂ} (X : Relative.Column J G) (hδ : Relative.Room X.K B' δ i.val) :
    L.FreezingOn M bg J i (P.smoothAt t q δ G) :=
  ht.freezing_approx hl F.openJ hs hb hu hq (P.feed_ord F.openJ _) X hδ.pos hδ.one

end Hilbert16.Flags.Layout.SmallSlope
