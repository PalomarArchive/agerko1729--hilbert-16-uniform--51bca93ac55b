module

public import Hilbert16.Flags.ArcChoice

@[expose] public section

/-! Analytic ordinary data with a fixed disc bound
supply the accuracy needed at every Taylor order. -/

noncomputable section
open Function Set Filter Topology Complex Metric
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {w : ι → ℝ} {F : Point n (ι → ℂ) → ℂ}
  (φ : β → ℂ → ι → ℂ) {g : β → ℂ → ℂ} {a : β → ℝ}

def Around := ∃ r ∈ Ioc (0:ℝ) 1,∃ K ≥ 0,∀ᶠ x in m,
  ∀ z ∈ closedBall (P.u x:ℂ) r,AnalyticAt ℂ (φ x) z ∧ ‖φ x z‖ ≤ K

def observed (v : β → ℝ) (x : β) := φ x (Flags.point (P.u x) (v x))

variable {P φ}
theorem Around.moved (h : P.Around φ) (w : ι → ℝ) (ha : Tendsto a m (𝓝 0)) :
    (P.moved w a ha).Around (translate φ w a) := by
  obtain ⟨r,hr,K,hK,h⟩ := h
  refine ⟨r,hr,K+‖lift w‖,by positivity,?_⟩
  filter_upwards [h,ha.norm.eventually_le_const (by simp : ‖(0:ℝ)‖ < 1)] with x h ha z hz
  obtain ⟨hh,hk⟩ := h _ hz
  refine ⟨hh.add analyticAt_const,(norm_add_le _ _).trans (add_le_add hk ?_)⟩
  rw [norm_smul,norm_real]
  exact mul_le_of_le_one_left (norm_nonneg _) ha

theorem Corrects.accurate {v : β → ℝ} (h : P.Corrects bg w F φ g) (ha : P.Data φ)
    (hh : P.Around φ) (hv : Tendsto v m (𝓝 0)) : (h.arc ha).accurate v (P.observed φ v) := by
  obtain ⟨r,hr,K,hK,hh⟩ := hh
  intro d
  refine ⟨(DiscEstimate.cost r)^(d+3)*K,?_⟩
  filter_upwards [hh,ha.center,ha.real,ha.analytic,hv.abs.eventually_le_const (by simpa using hr.1)] with x hh hc he ha' hv
  let Q := (h.arc ha).stream v (P.observed φ v) d x
  have hq : Q.place.re = P.u x := point_re _ _
  refine Q.close_bounds (φ := φ x) hr.1 hr.2 hK (by rw [hq];exact hc) ?_ rfl (by rw [hq];exact hh) ?_
  · intro j
    rw [hq]
    exact (living_jet ha' he _).symm
  rw [show Q.place.im = v x from point_im _ _]
  exact hv

variable {d : ℕ} {Q : β → Gaussian.Request ι d} {C : ℝ} (hq : Gaussian.Request.Receding Q y C m)
include hq

theorem around_requests (P : L.ArcCenters m B y) : P.Around (fun x => (Q x).path y 1 0) := by
  refine ⟨1,⟨one_pos,le_rfl⟩,‖lift y‖+1,by positivity,?_⟩
  filter_upwards [hq.in_strip (continuous_norm.continuousAt.eventually (eventually_le_nhds (lt_add_one _)))]
    with x hx z hz
  have he := (abs_im_le_norm (z-(P.u x:ℂ))).trans (show ‖z-(P.u x:ℂ)‖ ≤ 1 by simpa only [mem_closedBall,dist_eq_norm] using hz)
  exact ⟨(Q x).analytic _ _ _ z,hx _ (by simpa using he)⟩

theorem requests (P : L.ArcCenters m B y)
    (he : ∀ᶠ x in m,(Q x).place.re = P.u x ∧ (Q x).center = P.val x) :
    P.Data (fun x => (Q x).path y 1 0) := by
  refine ⟨.of_forall fun x => (Q x).analytic _ _ _ _,.of_forall fun x => .of_forall fun u => ?_,?_,?_⟩
  · funext i
    have hh := congrFun ((Q x).symmetric y 1 0 (u:ℂ)) i
    rw [conj_ofReal,comp_apply] at hh
    exact recover (conj_eq_iff_im.mp hh.symm)
  · filter_upwards [he] with x hh
    rw [← hh.1,(Q x).first,hh.2]
  intro j hj
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hq.uniform j hε] with x hx
  rw [Gaussian.Request.complexJet,dist_eq_norm]
  simpa only [ite_eq_right hj.ne'] using hx (P.u x:ℂ) (by simp)

end Hilbert16.Flags.Layout.ArcCenters

