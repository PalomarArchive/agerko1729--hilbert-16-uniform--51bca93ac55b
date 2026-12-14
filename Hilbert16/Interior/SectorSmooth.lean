module

public import Hilbert16.Transfer.Freeze.Smooth
public import Hilbert16.Interior.SectorCutoff
public import Hilbert16.Interior.SectorRelease
public import Hilbert16.Interior.SectorClimb
public import Hilbert16.Interior.SectorCollect

@[expose] public section

/-! # Certification of a smoothed inverse-power jet on all lower bands -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace Canvas
variable {r i : Fin (n+1)} (P : L.Canvas bg J)
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}
open Moving
variable {t : Fin (n+1)} {δ : ℝ} {H : ℕ → Point n Y → ℂ} {C K' : ℝ}
open Gevrey
open SmallSlope (cutoff cutoff_eq)


variable {G : ℕ → Y → ℂ}
def jets (t : Fin (n+1)) (G : ℕ → Y → ℂ) (j : ℕ) (x : Point n Y) := G j x.2*(x.1 t)⁻¹^j
def smooth (t : Fin (n+1)) (δ : ℝ) (G : ℕ → Y → ℂ) := cutoff t δ (jets t G)
def coeff (a : Y → ℂ) (G : ℕ → Y → ℂ) (j : ℕ) (y : Y) := G j y * Complex.exp (-a y)^j

variable (F : Relative.Column J G) (ht : L.dep t) (hi : L.child t ≤ i) (hu : i < t)
include F ht hi hu

omit hu in
lemma coefficients : P.Coefficients t i (jets t G) F.C F.K := by
  intro β m _ A B U p T ord K h hs
  obtain ⟨M,hM⟩ := h.control
  filter_upwards [(T.dependent_log (k:=0) ht hi hM).filter_mono (T.annulus_zone _ _),
    (h.band.higher (Fin.zero_le i)).mem.filter_mono (T.annulus_zone _ _)] with x hx hy j
  have he : AnalyticAt ℂ (fun w : ℂ × Y => T.Z t (x.1,w.1)) (x.2,ord x) :=
    (hx.1.comp_of_eq analyticAt_fst rfl).cexp
  refine ⟨((F.hol j _ (h.subset hy)).comp_of_eq analyticAt_snd rfl).mul ((he.inv (Complex.exp_ne_zero _)).fun_pow j),?_⟩
  rw [T.modulus_eq,div_eq_mul_inv,← norm_inv]
  exact F.term (h.subset hy) j

variable (hd : 0 < δ) (hs : F.K*δ ≤ 1/4)
include hd hs

lemma smooth_limit : P.Converges i (smooth t δ G) (G 0) := by
  apply limit_cutoff ht hi hu (P.coefficients F ht hi) hd F.pref F.base hs
  intro β m _ A B U p T ord K h _ k hk y hy he
  have hv : T.eval ord (jets t G 0) = G 0 ∘ ord := by funext x; simp [eval,jets]; rfl
  rw [hv]; exact (F.hol _ _ (h.subset hy)).continuousAt.tendsto.comp he

omit hi hu in
lemma smooth_approx (hr : P.Ready (L.coeff t)) (ha : AnalyticOnNhd ℂ (bg t) J) :
    P.Approx (smooth t δ G) (fun j => coeff (bg t) G j ∘ Prod.snd) (L.child t) (L.coeff t) := by
  intro d N hN _ β m _ A B U p T ord K h hA edge he
  let i := L.child t
  let a := fun y => Complex.exp (-bg t y)
  obtain ⟨M,hM⟩ := h.band.compact.exists_bound_of_continuousOn (ha.neg.cexp.continuousOn.mono h.subset)
  have hu := L.child_lt ht
  have hf := fixed_cutoff ht le_rfl hu (P.coefficients F ht le_rfl) hd F.pref F.base hs h hA N
  refine Ready.estimate (L.head_child ht) hr hA he (ord:=ord) (C:=2*major F.C F.K N * M^N) hN.le ?_
  filter_upwards [hf.filter_mono he.annulus,h.proper.filter_mono (he.zone.trans (T.zone_le (Fin.zero_le _) 0)),
    (h.band.higher (Fin.zero_le i)).mem.filter_mono he.zone] with x hx hv hy
  let u := T.point ord x
  have hk : (u.1 t)⁻¹ = weighted (L.coeff t) u * a u.2 := by
    unfold weighted a
    rw [← Complex.exp_add,← neg_add,Complex.exp_neg,← hv _ ht]
  have hq : partialRead N (L.coeff t) (fun j => coeff (bg t) G j ∘ Prod.snd) u =
      ∑ j ∈ Finset.range N,jets t G j u := by
    apply Finset.sum_congr rfl
    intro j _
    rw [jets,hk,mul_pow]; unfold coeff a; simp only [Function.comp_apply]; ring
  rw [Finset.sum_apply,T.modulus_eq] at hx
  change ‖smooth t δ G u-partialRead _ _ _ u‖ ≤ _
  rw [hq]
  refine hx.trans ?_
  rw [div_eq_mul_inv,← inv_pow,← norm_inv]
  change 2*major _ _ _ * ‖(u.1 t)⁻¹‖^N ≤ _*‖weighted _ u‖^N
  rw [hk,norm_mul,mul_pow,mul_right_comm (2*major F.C F.K N),mul_assoc (2*major F.C F.K N)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (hM _ hy) N) (by positivity))
    (mul_nonneg zero_le_two (major_nonneg F.pref F.base _))

variable [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]

lemma smooth_valid : P.Valid i (smooth t δ G) :=
  valid_cutoff ht hi hu (P.coefficients F ht hi) hd F.pref F.base hs

lemma smooth_frozen (ha : AnalyticOnNhd ℂ (bg t) J)
    (hl : ∀ y ∈ J,∀ᶠ z in 𝓝 y,∀ k,AnalyticAt ℂ (G k) z ∧ ‖G k z‖ ≤ Gevrey.major (2*F.C) (3/2*F.K) k) :
    P.Frozen i (smooth t δ G) :=
  fun M hM => FreezingOn.smooth F ht hi hu hd hs hl ha (P.positive (hM M le_rfl))

theorem smooth_normal (hr : P.Ready (L.coeff t)) (ha : AnalyticOnNhd ℂ (bg t) J)
    (hf : ∀ y ∈ J,∀ᶠ z in 𝓝 y,∀ k,AnalyticAt ℂ (G k) z ∧ ‖G k z‖ ≤ Gevrey.major (2*F.C) (3/2*F.K) k) :
    P.Normal (smooth t δ G) i.isLt (G 0) := by
  have hg j : AnalyticOnNhd ℂ (coeff (bg t) G j) J :=
    fun _ hy => (F.hol j _ hy).mul ((ha _ hy).neg.cexp.fun_pow _)
  have h₀ : coeff (bg t) G 0 = G 0 := by funext y; simp [coeff]
  have hv := L.child_lt ht
  have he := P.smooth_approx F ht hd hs hr ha
  have hh : P.Normal (smooth t δ G) (L.child t).isLt (G 0) :=
    Approx.supports (L.head_child ht) he (P.smooth_valid F ht le_rfl hv hd hs) (P.smooth_frozen F ht le_rfl hv hd hs ha hf)
      (fun _ => P.smooth_limit F ht le_rfl hv hd hs)
      (fun j => (P.ordinary (hg j) _).change And.right (fun h => h.1 ▸ h₀))
  exact climb hh hi (fun _ hk hl => P.smooth_valid F ht hk.le (hl.trans_lt hu) hd hs)
    (fun _ hk hl => P.smooth_frozen F ht hk.le (hl.trans_lt hu) hd hs ha hf)
    (fun _ hk hl _ => P.smooth_limit F ht hk.le (hl.trans_lt hu) hd hs)

end Canvas
end Hilbert16.Flags.Layout
