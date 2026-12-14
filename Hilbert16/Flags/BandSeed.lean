module

public import Hilbert16.Flags.RealBand

@[expose] public section

/-! The Taylor predictor and the correction are both
intrinsic to the field along the prescribed ordinary arc. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)

def provision (d : ℕ) (x : β) := prolong (φ x) (lift w) (seed (P.equation bg w F φ x) d)

def landing (x : β) := prolong (φ x) (lift w) (BandRoot.solve (P.equation bg w F φ x))

def atHeight (v : β → ℝ) (x : β) := Flags.point (P.u x) (v x)

variable {P bg w F φ} {c : ℝ} {g : β → ℂ → ℂ}

variable [l.NeBot]
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  {W₀ : Filter (Point n (ι → ℂ))} (hp : L.PivotProfile y bg (lift w) F c W₀)
  (ha : P.Data φ) (h : (P.solved hg hs hp).Corrects bg w F (translate φ w (P.move bg w F)) g)
include hg hs hp ha h

namespace Corrects
abbrev proxy : (P.solved hg hs hp).RootArc bg (lift w) F :=
  h.arc (ha.moved _ _ (P.real_solve hg hs hp).1)

variable (v : β → ℝ)
local notation "H" => P.equation bg w F φ
local notation "R" => proxy hg hs hp ha h
local notation "T" => P.observed (translate φ w (P.move bg w F)) v

lemma coefficient (j : ℕ) (hj : 0 < j) :
    ∀ᶠ x in m,iteratedDeriv j (along (H x)) (P.u x) = (R).solved j x := by
  filter_upwards [agrees hg hs hp ha h,h] with x hv h
  rw [hv.jet]
  change iteratedDeriv j ((fun _ : ℂ => (P.move bg w F x:ℂ))+g x) _ = _
  have hh : AnalyticAt ℂ (g x) (P.u x:ℂ) := h.1
  rw [iteratedDeriv_add contDiffAt_const hh.contDiffAt,iteratedDeriv_const,ite_eq_right hj.ne',zero_add];rfl

lemma seed_eq (d : ℕ) :
    ∀ᶠ x in m,seed (H x) d (P.atHeight v x) = (P.move bg w F x:ℂ)+(R).series v d x := by
  have hh : ∀ᶠ x in m,∀ j : Fin (d+2),iteratedDeriv (j.val+1) (along (H x)) (P.u x) = (R).solved (j.val+1) x :=
    eventually_all.mpr fun _ => coefficient hg hs hp ha h _ (by omega)
  filter_upwards [ha.center,hh] with x hc hh
  simp only [seed,atHeight,point_im,point_re,hh]
  rw [along,move_eq hc];rfl

lemma move_fiber (x : β) (s : ℂ) :
    H x (P.atHeight v x,(P.move bg w F x:ℂ)+s) = (R).fiber v T x s := by
  rw [equation,add_smul,← add_assoc];rfl

lemma select_eq :
    ∀ᶠ x in m,BandRoot.solve (H x) (P.atHeight v x) = (P.move bg w F x:ℂ)+(R).selection v T 3 x := by
  filter_upwards [seed_eq hg hs hp ha h v 3] with x hx
  rw [BandRoot.solve,hx,add_assoc]
  simp only [add_assoc,move_fiber hg hs hp ha h]
  rfl

lemma reaches (d : ℕ) :
    ∀ᶠ x in m,P.provision bg w F φ d x (P.atHeight v x) = (R).pose v T d x ∧
      P.landing bg w F φ x (P.atHeight v x) = (R).chosen v T x := by
  filter_upwards [seed_eq hg hs hp ha h v d,select_eq hg hs hp ha h v] with x h₁ h₂
  simp only [provision,landing,prolong,h₁,h₂,add_smul,← add_assoc]
  exact ⟨rfl,rfl⟩

lemma safe (hc : (R).Captured v T 3 4) : ∀ᶠ x in m,Safe (H x) (P.atHeight v x) := by
  filter_upwards [seed_eq hg hs hp ha h v 3,select_eq hg hs hp ha h v,hc.close,hc.zero,hc.unique] with x h₁ h₂ h₃ h₄ h₅
  have hh : (P.atHeight v x).im = v x := point_im _ _
  rw [Safe,h₁,h₂,dist_add_left,hh,move_fiber hg hs hp ha h]
  refine ⟨h₃,h₄,fun t ht hz => ?_⟩
  let s := t - (P.move bg w F x:ℂ)
  have he : t = (P.move bg w F x:ℂ)+s := by simp [s]
  rw [he,dist_add_left] at ht
  rw [he,move_fiber hg hs hp ha h] at hz
  rw [he,h₅ s ht hz]

end Corrects
end Hilbert16.Flags.Layout.ArcCenters



