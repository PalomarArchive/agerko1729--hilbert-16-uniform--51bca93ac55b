module

public import Hilbert16.Flags.SideCapture

@[expose] public section

/-! The order of the seed can be chosen before solving on
a whole side of fixed exponent. -/

noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.BandRoot
variable (H : ℂ × ℂ → ℂ) (d : ℕ)

def solveAt (z : ℂ) := seed H d z + nearestZero (fun s => H (z,seed H d z+s))

lemma solveAt_axis (u : ℝ) (hz : H (u,along H u) = 0) : solveAt H d u = along H u := by
  have he : nearestZero (fun s => H (u,along H u+s)) = 0 :=
    nearestZero_eq (r := 0) (by simp) (by simpa) (fun y hy _ => norm_le_zero_iff.mp hy)
  rw [solveAt,seed_axis,he,add_zero]

variable {H} {g : ℂ → ℂ} {u : ℝ}
namespace Germ
variable (h : Germ H g u)
include h

lemma agreesAt : solveAt H d ∘ ofReal =ᶠ[𝓝 u] along H := by
  filter_upwards [h.agrees, continuous_ofReal.continuousAt.eventually h.zeros] with t he hz
  exact solveAt_axis H d t (by rw [he];exact hz)

end Germ

def SafeAt (H : ℂ × ℂ → ℂ) (d : ℕ) (z : ℂ) :=
  dist (solveAt H d z) (seed H d z) ≤ |z.im|^(d+1)/2 ∧ H (z,solveAt H d z) = 0 ∧
    ∀ t,dist t (seed H d z) ≤ |z.im|^(d+1) → H (z,t) = 0 → t = solveAt H d z

theorem Germ.holomorphicAt {z : ℂ} (h : Germ H g z.re) (ha : AnalyticAt ℂ H (z,solveAt H d z))
    (hd : deriv (fun t => H (z,t)) (solveAt H d z) ≠ 0) (hs : ∀ᶠ s in 𝓝 z,SafeAt H d s) :
    AnalyticAt ℂ (solveAt H d) z :=
  trial_analytic ha hd (h.continuous_seed d rfl) (continuous_im.continuousAt.abs.pow (d+1)) hs

end Hilbert16.Flags.BandRoot


open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)

def landingAt (s : ℕ) (x : β) := prolong (φ x) (lift w) (BandRoot.solveAt (P.equation bg w F φ x) s)


variable {P bg w F φ} {c : ℝ} {g : β → ℂ → ℂ}

variable [l.NeBot]
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  {W₀ : Filter (Point n (ι → ℂ))} (hp : L.PivotProfile y bg (lift w) F c W₀)
  (ha : P.Data φ) (h : (P.solved hg hs hp).Corrects bg w F (translate φ w (P.move bg w F)) g)
include hg hs hp ha h

namespace Corrects
variable (v : β → ℝ)
local notation "H" => P.equation bg w F φ
local notation "R" => proxy hg hs hp ha h
local notation "T" => P.observed (translate φ w (P.move bg w F)) v

variable (s : ℕ)

lemma select_at :
    ∀ᶠ x in m,BandRoot.solveAt (H x) s (P.atHeight v x) = (P.move bg w F x:ℂ)+(R).selection v T s x := by
  filter_upwards [seed_eq hg hs hp ha h v s] with x hx
  rw [BandRoot.solveAt,hx,add_assoc]
  simp only [add_assoc,move_fiber hg hs hp ha h]
  rfl

lemma reaches_at (d : ℕ) :
    ∀ᶠ x in m,P.provision bg w F φ d x (P.atHeight v x) = (R).pose v T d x ∧
      P.landingAt bg w F φ s x (P.atHeight v x) = (R).chosenAt v T s x := by
  filter_upwards [seed_eq hg hs hp ha h v d,select_at hg hs hp ha h v s] with x h₁ h₂
  simp only [provision,landingAt,prolong,h₁,h₂,add_smul,← add_assoc]
  exact ⟨rfl,rfl⟩

lemma safe_at (hc : (R).Captured v T s (s+1) W₀) : ∀ᶠ x in m,SafeAt (H x) s (P.atHeight v x) := by
  filter_upwards [seed_eq hg hs hp ha h v s,select_at hg hs hp ha h v s,hc.close,hc.zero,hc.unique] with x h₁ h₂ h₃ h₄ h₅
  have hh : (P.atHeight v x).im = v x := point_im _ _
  rw [SafeAt,h₁,h₂,dist_add_left,hh,move_fiber hg hs hp ha h]
  refine ⟨h₃,h₄,fun t ht hz => ?_⟩
  let s := t - (P.move bg w F x:ℂ)
  have he : t = (P.move bg w F x:ℂ)+s := by simp [s]
  rw [he,dist_add_left] at ht
  rw [he,move_fiber hg hs hp ha h] at hz
  rw [he,h₅ s ht hz]

lemma seam_at (d : ℕ) :
    ∀ᶠ x in m,P.provision bg w F φ d x ∘ ofReal =ᶠ[𝓝 (P.u x)] (R).path x ∘ ofReal ∧
      P.landingAt bg w F φ s x ∘ ofReal =ᶠ[𝓝 (P.u x)] (R).path x ∘ ofReal := by
  filter_upwards [agrees hg hs hp ha h] with x hh
  constructor
  · filter_upwards [hh.agrees] with u hu
    rw [comp_apply,comp_apply,branch_path,provision,prolong,seed_axis,hu];rfl
  filter_upwards [(hh.agreesAt s).trans hh.agrees] with u hu
  rw [comp_apply,comp_apply,branch_path,landingAt,prolong]
  exact congrArg (fun a => φ x u + a • lift w) hu

lemma landAt_jets (d : ℕ) (hd : 0 < d) :
    (P.scene bg (P.landingAt bg w F φ s) v).TargetJets bg ((R).request v ((R).chosenAt v T s) d) :=
  ⟨hd,.of_forall fun _ => rfl,(reaches_at hg hs hp ha h v s d).mono (fun _ h => h.2.symm),
    scene_reach hg hs hp ha h v ((seam_at hg hs hp ha h s d).mono fun _ h => h.2)⟩

end Corrects
end Hilbert16.Flags.Layout.ArcCenters



