module

public import Hilbert16.Flags.ArcPredictor

@[expose] public section

/-! Existence and uniqueness within the trial disc
identify the correction independently of the moving family. -/

noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters.RootArc
open Complexify Transfer
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} {P : L.ArcCenters m B y}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {w : ι → ℂ} {F : Point n (ι → ℂ) → ℂ} {c : ℂ}
  (R : P.RootArc bg w F) (v : β → ℝ) (t : β → ι → ℂ)

def picked (d : ℕ) (x : β) :=
  L.jointPoint bg (P.a x) (Flags.point (P.u x) (v x),t x + R.selection v t d x • w)

structure Captured (d N : ℕ) (W₀ : Filter (Point n (ι → ℂ)) := L.interiorFilter bg (lift y)) : Prop where
  residual : (R.selection v t d - R.series v d) =o[m] (fun x => |v x|^N)
  interior : Tendsto (R.picked v t d) m W₀
  zero : ∀ᶠ x in m,R.fiber v t x (R.selection v t d x) = 0
  unique : ∀ᶠ x in m,∀ s,dist s (R.series v d x) ≤ |v x|^N → R.fiber v t x s = 0 → s = R.selection v t d x

variable {v t}
def Padded (v : β → ℝ) (t : β → ι → ℂ) (d : ℕ) :=
  ∃ ε > 0,∀ᶠ x in m,Flags.point (P.u x) (v x) ∈
    L.targetCore (P.a x) ((R.predictor v t d).background x) B (Fin.last n) (1+ε)

variable [l.NeBot]
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  {W₀ : Filter (Point n (ι → ℂ))} (hp : L.PivotProfile y bg w F c W₀)
include hg hs hp

theorem identify {C : ℝ} (hv : Tendsto v m (𝓝 0))
    (ht : ∀ᶠ x in m,(R.stream v t (d+2) x).close C)
    (hu : ∃ s,(R.predictor v t (d+2)).Solves y bg w F s (d+3) W₀) :
    R.Captured v t (d+2) (d+3) W₀ := by
  obtain ⟨s,hs',hi,hq⟩ := hu
  let X := R.predictor v t (d+2)
  have he := R.reaches hg hs hp (by omega) hv ht
  have ha : X.discSize (d+3) = fun x => |v x|^(d+3) := by
    funext x
    change |(Flags.point _ _).im|^_ = _
    rw [point_im]
  have hv : ∀ᶠ x in m,‖s x‖ ≤ |v x|^(d+3) ∧ R.fiber v t x (R.series v (d+2) x+s x) = 0 ∧
      ∀ u,‖u‖ ≤ |v x|^(d+3) → R.fiber v t x (R.series v (d+2) x+u) = 0 → u = s x := by
    filter_upwards [he,hq] with x he hq
    have hh (u : ℂ) : L.trialField bg w F (X.point x) u = R.fiber v t x (R.series v (d+2) x+u) := congrArg F (he u)
    exact ⟨(congrFun ha x) ▸ hq.1,(hh _).symm.trans hq.2.1,fun u h₁ h₂ => hq.2.2 u ((congrFun ha x).symm ▸ h₁) ((hh u).trans h₂)⟩
  have hu : R.selection v t (d+2) =ᶠ[m] R.series v (d+2) + s := by
    filter_upwards [hv] with x hx
    exact congrArg _ (nearestZero_eq hx.1 hx.2.1 hx.2.2)
  have h₀ : s =ᶠ[m] R.selection v t (d+2) - R.series v (d+2) := by
    filter_upwards [hu] with x hu
    simp only [Pi.sub_apply,hu,Pi.add_apply,add_sub_cancel_left]
  refine ⟨hs'.congr' h₀ (.of_forall (congrFun ha)),hi.congr' ?_,?_,?_⟩
  · filter_upwards [he,hu] with x he hu
    rw [picked,hu];exact he _
  · filter_upwards [hu,hv] with x hu hv
    rw [hu];exact hv.2.1
  filter_upwards [hu,hv] with x hu hv u h₁ h₂
  rw [dist_eq_norm] at h₁
  have hk := hv.2.2 _ h₁ (by rw [add_sub_cancel];exact h₂)
  rw [hu,Pi.add_apply,← hk,add_sub_cancel]

omit hp in
theorem capture (hp : L.PivotProfile y bg w F c) (hd : 0 < d) {C : ℝ} (hv : Tendsto v m (𝓝 0))
    (ht : ∀ᶠ x in m,(R.stream v t (d+2) x).close C) (hu : R.Padded v t (d+2)) :
    R.Captured v t (d+2) (d+3) := by
  obtain ⟨ε,he,hu⟩ := hu
  exact R.identify hg hs hp hv ht (R.buffered hg hs hp hd hv (R.predicts ht) he hu)

end Hilbert16.Flags.Layout.ArcCenters.RootArc


