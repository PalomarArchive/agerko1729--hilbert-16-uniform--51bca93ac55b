module

public import Hilbert16.Flags.ArcRefinement
public import Hilbert16.Flags.ImplicitSeam
public import Hilbert16.Flags.StreamTaylor

@[expose] public section

/-! One fixed selection is accurate to arbitrary height
order and carries receding interpolation data. -/

noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters.RootArc
open Complexify Transfer
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} {P : L.ArcCenters m B y}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {w : ι → ℂ} {F : Point n (ι → ℂ) → ℂ} {c : ℂ}
  (R : P.RootArc bg w F) (v : β → ℝ) (t : β → ι → ℂ)

def accurate := ∀ d,∃ C,∀ᶠ x in m,(R.stream v t d x).close C

def chosen (x : β) := t x + R.selection v t 3 x • w

variable {v t}
theorem Captured.close {W₀ : Filter (Point n (ι → ℂ))} {k : ℕ} (h : R.Captured v t d k W₀) :
    ∀ᶠ x in m,dist (R.selection v t d x) (R.series v d x) ≤ |v x|^k/2 := by
  filter_upwards [h.residual.bound (by norm_num : (0:ℝ)<1/2)] with x hx
  rw [Pi.sub_apply,Real.norm_of_nonneg (by positivity)] at hx
  rw [dist_eq_norm]
  linarith

variable [l.NeBot]
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  (hp : L.PivotProfile y bg w F c)
  (hv : Tendsto v m (𝓝 0)) (ht : R.accurate v t) (hu : R.Padded v t 3)
include hg hs hp hv ht hu

theorem capture_all (hd : 3 ≤ d) : R.Captured v t d (d+1) := by
  obtain ⟨e,rfl⟩ : ∃ e,d = e+2 := ⟨d-2,by omega⟩
  have ha := Padded.refine R hg hs hp hv (by omega) hd (ht 3).choose_spec (ht (e+2)).choose_spec hu
  exact R.capture hg hs hp (d := e) (by omega) hv (ht (e+2)).choose_spec ha

theorem selected_error (d : ℕ) :
    (R.selection v t 3 - R.series v d) =o[m] (fun x => |v x|^(d+3)) := by
  have ha := R.capture_all hg hs hp hv ht hu (show 3 ≤ d+3 by omega)
  have hb := R.capture_all hg hs hp hv ht hu (d := 3) le_rfl
  have he := Captured.agree R hg hs hp hv (show 3 ≤ d+3 by omega) hb ha
  have h₁ := ha.residual.trans_isBigO (height_dominates hv (show d+3 ≤ d+3+1 by omega))
  have h₂ := R.series_tail hg hs hp hv (show d ≤ d+3 by omega)
  refine (h₁.add h₂).congr' ?_ .rfl
  filter_upwards [he] with x he
  simp only [Pi.sub_apply,sub_add_sub_cancel,he]

theorem chosen_close (d : ℕ) :
    ∃ C,Gaussian.Request.Receding (R.request v (R.chosen v t) d) y C m := by
  obtain ⟨C,hC⟩ := ht d
  refine ⟨‖w‖+C,R.recedes hg hs hp hv ?_⟩
  filter_upwards [R.predicts hC,(R.selected_error hg hs hp hv ht hu d).bound one_pos] with x hx hu
  let X := R.request v (R.pose v t d) d x
  change ‖R.chosen v t x-X.taylor‖ ≤ (‖w‖+C)*|(Flags.point _ _).im|^(d+3)
  rw [point_im,add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (R.pose v t d x) _).trans (add_le_add ?_ ?_)
  · rw [chosen,pose,add_sub_add_left_eq_sub,← sub_smul,norm_smul,mul_comm]
    rw [Pi.sub_apply,one_mul,Real.norm_of_nonneg (by positivity)] at hu
    exact mul_le_mul_of_nonneg_left hu (norm_nonneg _)
  change ‖R.pose v t d x-X.taylor‖ ≤ C*|(Flags.point _ _).im|^(d+3) at hx
  rwa [point_im] at hx

end Hilbert16.Flags.Layout.ArcCenters.RootArc



