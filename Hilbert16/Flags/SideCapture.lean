module

public import Hilbert16.Flags.ZoneSolve

@[expose] public section

/-! Every refinement of a sufficiently high order predictor
gives the same exact root on the sides. -/

noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters.RootArc
open Complexify Transfer
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} {P : L.ArcCenters m B y}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {w : ι → ℂ} {F : Point n (ι → ℂ) → ℂ} {c : ℂ}
  (R : P.RootArc bg w F) (v : β → ℝ) (t : β → ι → ℂ)

def chosenAt (s : ℕ) (x : β) := t x + R.selection v t s x • w

def InZone (A p : ℝ) (d : ℕ) :=
  ∀ᶠ x in m,Flags.point (P.u x) (v x) ∈ L.targetZone (P.a x) ((R.predictor v t d).background x) A B p (Fin.last n)

variable {v t} [l.NeBot] {A p q : ℝ} {e s : ℕ}
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  (hp : L.WidePivot y bg w F c A) (hv : Tendsto v m (𝓝 0)) (ht : R.accurate v t) (h₂ : 2 ≤ p)
include hg hs hp hv ht h₂

theorem InZone.larger (hd : p ≤ (d:ℝ)) (he : d ≤ e) (hq : p < q) (hr : R.InZone v t A p d) :
    R.InZone v t A q e := by
  have hd' : 0 < d := by exact_mod_cast (show (0:ℝ) < d by linarith)
  let X := R.predictor v t d
  let Y := R.predictor v t e
  have ha := R.recedes hg hs hp.profile hv (R.predicts (ht d).choose_spec)
  have hb := R.recedes hg hs hp.profile hv (R.predicts (ht e).choose_spec)
  have hX : X.TargetJets bg _ := request_jets P.far _ hg ha hd'
  have hY : Y.TargetJets bg _ := request_jets P.far _ hg hb (hd'.trans_le he)
  have hj : (Y.ord-X.ord) =O[m] (fun x => |(X.place x).im|^(d+3)) := by
    refine IsBigO.of_bound ‖w‖ ?_
    filter_upwards [(R.series_tail hg hs hp.profile hv he).bound one_pos] with x hx
    change ‖t x+R.series v e x • w-(t x+R.series v d x • w)‖ ≤ ‖w‖ * ‖|(Flags.point (P.u x) (v x)).im|^(d+3)‖
    rw [add_sub_add_left_eq_sub,← sub_smul,norm_smul,point_im,mul_comm]
    rw [one_mul] at hx
    exact mul_le_mul_of_nonneg_left hx (norm_nonneg w)
  exact (hX.compare_zone (U := Y) ha hg hs rfl rfl hY.reach d hj hp.pos h₂ hq hd hr).mono fun _ h => h.1

variable (hd : p+3 ≤ (s:ℝ)) (hu : R.InZone v t A p s)
include hd hu

theorem capture_zone (he : s ≤ e) : R.Captured v t e (e+1) (L.wideFilter y bg A) := by
  have he' : (s:ℝ) ≤ e := by exact_mod_cast he
  have h₃ : 2 ≤ e := by exact_mod_cast (show (2:ℝ) ≤ e by linarith)
  obtain ⟨d,rfl⟩ : ∃ d,e=d+2 := ⟨e-2,by omega⟩
  have hc := InZone.larger R hg hs hp hv ht h₂ (d := s) (by linarith) he (lt_add_one p) hu
  have hr := R.recedes hg hs hp.profile hv (R.predicts (ht (d+2)).choose_spec)
  have hq : (R.predictor v t (d+2)).TargetJets bg _ := request_jets P.far _ hg hr (by omega)
  have hh := TargetFamily.BufferedZone.mk hq hr (by linarith : 2 ≤ p+1) hc P.far
  have hd' : p+1 ≤ (d:ℝ) := by push_cast at he';linarith
  exact R.identify hg hs hp.profile hv (ht (d+2)).choose_spec
    (TargetFamily.solve_zone hp hg hs hh hd' (R.vanishes hg hs hp.profile))

theorem zone_error (d : ℕ) :
    (R.selection v t s - R.series v d) =o[m] (fun x => |v x|^(d+3)) := by
  have ha := R.capture_zone hg hs hp hv ht h₂ hd hu (show s ≤ s+d+3 by omega)
  have hb := R.capture_zone hg hs hp hv ht h₂ hd hu (e := s) le_rfl
  have he := Captured.agree R hg hs hp.profile hv (show s ≤ s+d+3 by omega) hb ha
  have h₁ := ha.residual.trans_isBigO (height_dominates hv (show d+3 ≤ s+d+3+1 by omega))
  have h₂ := R.series_tail hg hs hp.profile hv (show d ≤ s+d+3 by omega)
  refine (h₁.add h₂).congr' ?_ .rfl
  filter_upwards [he] with x he
  simp only [Pi.sub_apply,sub_add_sub_cancel,he]

theorem zone_close (d : ℕ) :
    ∃ C,Gaussian.Request.Receding (R.request v (R.chosenAt v t s) d) y C m := by
  obtain ⟨C,hC⟩ := ht d
  refine ⟨‖w‖+C,R.recedes hg hs hp.profile hv ?_⟩
  filter_upwards [R.predicts hC,(R.zone_error hg hs hp hv ht h₂ hd hu d).bound one_pos] with x hx hu
  let X := R.request v (R.pose v t d) d x
  change ‖R.chosenAt v t s x-X.taylor‖ ≤ (‖w‖+C)*|(Flags.point _ _).im|^(d+3)
  rw [point_im,add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (R.pose v t d x) _).trans (add_le_add ?_ ?_)
  · rw [chosenAt,pose,add_sub_add_left_eq_sub,← sub_smul,norm_smul,mul_comm]
    rw [Pi.sub_apply,one_mul,Real.norm_of_nonneg (by positivity)] at hu
    exact mul_le_mul_of_nonneg_left hu (norm_nonneg _)
  change ‖R.pose v t d x-X.taylor‖ ≤ C*|(Flags.point _ _).im|^(d+3) at hx
  rwa [point_im] at hx

end Hilbert16.Flags.Layout.ArcCenters.RootArc
