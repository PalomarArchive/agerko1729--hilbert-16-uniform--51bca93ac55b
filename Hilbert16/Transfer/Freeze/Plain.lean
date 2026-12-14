module

public import Hilbert16.Transfer.Relative.Book
public import Hilbert16.Transfer.Freeze.Affine

@[expose] public section

/-! Ambient holomorphic representatives of bounded functions of the
released logarithmic monomials. -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Layout
open Transfer Generated
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p}
  {ord : β × ℂ → Y} {i j r : Fin (n+1)} {e : ℝ}
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {c : Fin (n+1) → ℝ} {z : Point n Y}

lemma Through.word (hc : Through c i) (w : Point n Y) :
    Catalogue.word i (exponent i c) w = Complex.exp (-affineValue c (fun _ => 0) w) := by
  rw [word_full hc.support,affineValue,add_zero]

lemma Through.word_lower (hc : Through c i) (w : Point n Y) :
    Catalogue.word i (exponent i c) (lowerPoint i w) = Catalogue.word i (exponent i c) w := by
  rw [hc.word,hc.word,affine_lower hc.support]

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y]

lemma Through.word_hol (hc : Through c i) (w : Point n Y) :
    AnalyticAt ℂ (Catalogue.word i (exponent i c)) w := by
  rw [funext (hc.word (Y := Y))]
  exact (affine_analytic analyticAt_const).neg.cexp

set_option maxHeartbeats 300000 in
lemma Moving.Inputs.word_halo [m.NeBot] (h : T.Inputs bg J K ord) (e : ℝ) (hA : 0 < A)
    (hc : Through c i) (hb : Buffers A c) :
    Tendsto (fun v => Catalogue.word i (exponent i c) v.2) (T.halo ord i e) (𝓝 0) := by
  let F := affineValue c (fun _ : Y => 0)
  let u := T.halo ord i e
  have hb' : ∀ᶠ x in T.points 0 (T.zone hc.choose),‖(0:ℂ)‖ ≤ 0 := .of_forall fun _ => le_of_eq norm_zero
  have hu : Tendsto (fun v : Moving.Ambient β Y n => (F (T.point ord v.1)).re) u atTop :=
    (T.layer_large c hA hc.choose_spec.2 hb hb').comp
      ((T.halo_zone ord i e).mono_right (T.zone_le hc.choose_spec.1 0))
  have he := (h.affine_change i e (g := fun _ => 0) hc.support (fun _ _ => analyticAt_const)).gap (T.halo_large ord i e)
  have ha : Tendsto (fun v : Moving.Ambient β Y n => (F v.2).re) u atTop := by
    apply Filter.tendsto_atTop.mpr
    intro d
    filter_upwards [hu.eventually_ge_atTop (d+1),he.norm.eventually_lt_const (by simp : ‖(0:ℂ)‖ < 1)] with v hv hw
    change ‖F v.2 - F (T.point ord v.1)‖ < 1 at hw
    have hz := (Complex.abs_re_le_norm _).trans_lt hw
    rw [Complex.sub_re,abs_lt] at hz
    linarith [hz.1]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ha)).congr' (.of_forall fun v => ?_)
  simp only [comp_apply,hc.word,Complex.norm_exp,Complex.neg_re,F]

namespace SmallSlope
open scoped Classical
variable {V : L.View bg J r} {I : Type*} {M : Cluster.Letters I} {F : Cluster.Family M J}
  (P : SmallSlope V F) {S G : Point n Y → ℂ} {a : ℂ}

def Lift (i : Fin (n+1)) (S G : Point n Y → ℂ) (a : ℂ) :=
  (∀ z,L.Balanced bg z → S z = G (lowerPoint i z)) ∧
  ∀ {β : Type} {m : Filter β} [m.NeBot] {A B U p : ℝ} (T : L.Moving m A B U p)
    {ord : β × ℂ → Y} {K : Set Y},T.Inputs bg J K ord → P.SafeBook A → ∀ e : ℝ,
    (∀ᶠ v in T.halo ord i e,AnalyticAt ℂ G v.2) ∧ Tendsto (fun v => G v.2) (T.halo ord i e) (𝓝 a)

theorem lift_plain (hs : (P.book i).Plain J (L.proper bg) S (fun _ => a)) : ∃ G,P.Lift i S G a := by
  obtain ⟨H,hH,ha,hh⟩ := hs
  let C := P.book i
  have he (w : Point n Y) : C.args (lowerPoint i w) = C.args w :=
    Prod.ext rfl (funext fun s => Through.word_lower s.2 w)
  have ht (w : Point n Y) : AnalyticAt ℂ C.args w :=
    analyticAt_snd.prod (AnalyticAt.pi fun s => Through.word_hol s.2 w)
  refine ⟨H ∘ C.args,fun z hz => (hh z hz).trans (congrArg H (he z).symm),?_⟩
  intro β m _ A B U p T ord K h hs e
  have hv : Tendsto (fun v => (C.args v.2).2) (T.halo ord i e) (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun s => ?_
    have hb := P.book_safe hs i s
    change Buffers A (extend i.isLt (exponent i (P.vectors s.1))) at hb
    rw [extend_exponent s.2.support] at hb
    exact h.word_halo e hs.1.1.1 s.2 hb
  constructor
  · refine h.band.halo_compact i e fun u hu y hy _ ho => ?_
    have hw := ho.prodMk_nhds (hv.mono_left hu)
    filter_upwards [hw.eventually (hH y (h.subset hy)).eventually_analyticAt] with v hv
    exact hv.comp_of_eq (ht v.2) rfl
  intro D hD
  refine h.band.halo_compact i e fun u hu y hy _ ho => ?_
  have hw := (hH y (h.subset hy)).continuousAt.tendsto.comp (ho.prodMk_nhds (hv.mono_left hu))
  rw [ha y] at hw
  exact hw.eventually hD

end SmallSlope
end Hilbert16.Flags.Layout
