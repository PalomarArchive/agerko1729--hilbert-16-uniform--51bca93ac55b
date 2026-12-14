module

public import Hilbert16.Flags.Zone.Provision
public import Hilbert16.Flags.Zone.Padded

@[expose] public section

/-! Both the complex target and its real centre move by the
radius of the surrounding disc. -/

noncomputable section
open Function Set Filter Topology Metric Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} {P : L.ArcCenters m B y}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {w : ι → ℝ} {F : Point n (ι → ℂ) → ℂ}
  {φ : β → ℂ → ι → ℂ} {v r : β → ℝ} {d k : ℕ} {i j : Fin (n+1)} {R : ℝ}
  {c : ℝ} [l.NeBot] {W₀ : Filter (Point n (ι → ℂ))}
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (hp : L.PivotProfile y bg (lift w) F c W₀) (hi : L.incoming y bg F)
  (ha : P.Data φ) (hb : P.Around φ) (hv : Tendsto v m (𝓝 0)) (hr : Tendsto r m (𝓝 0))

local notation "Q" => P.provision bg w F φ d
local notation "X" => P.scene bg Q v
local notation "Y" => scene (ha.disc hb v hr) bg (Q ∘ Prod.fst) (im ∘ Prod.snd)
local notation "z" => P.atHeight v

private lemma real_dist (a b : ℂ) : dist (a.re:ℂ) (b.re:ℂ) ≤ dist a b := by
  simp only [dist_eq_norm,← ofReal_sub,norm_real,Real.norm_eq_abs]
  exact abs_re_le_norm (a-b)

private lemma real_close {u t : ℂ} {s : ℝ} (h : dist u t ≤ s) :
    (u.re:ℂ) ∈ closedBall t (|t.im|+s) := by
  refine (dist_triangle _ (t.re:ℂ) _).trans ?_
  have ht : dist (t.re:ℂ) t = |t.im| := by
    rw [dist_comm,dist_eq_norm,DiscEstimate.vertical_norm]
  linarith [real_dist u t]

include hg hs hp hi ha hb hv hr
lemma Data.provision_flip (hj : L.dep j) :
    ∀ᶠ a in surround m z r,
      ‖bg j (Q a.1 a.2) - bg j (Q a.1 (z a.1))‖ ≤ r a.1 ∧
      ‖bg j (Q a.1 a.2.re) - bg j (Q a.1 (z a.1).re)‖ ≤ r a.1 := by
  have hr' : Tendsto (fun x => |(z x).im|+r x) m (𝓝 0) := by
    simpa only [atHeight,point_im,abs_zero,zero_add] using hv.abs.add hr
  have ht := ha.provision_disc (d:=d) hg hs hp hi hb hv hr' hj
  refine surround.every.mpr ?_
  filter_upwards [ht] with x hx w hw
  have hh := dist_nonneg.trans hw
  have hu : dist w (z x) ≤ |(z x).im|+r x := hw.trans (le_add_of_nonneg_left (abs_nonneg _))
  have he := hx _ hu _ (mem_closedBall_self (add_nonneg (abs_nonneg _) hh))
  have hf := hx _ (real_close hw) _ (real_close (by rw [dist_self];exact hh : dist (z x) (z x) ≤ r x))
  rw [← dist_eq_norm w] at he
  rw [← dist_eq_norm (w.re:ℂ)] at hf
  exact ⟨he.trans hw,hf.trans ((real_dist _ _).trans hw)⟩

local notation "X'" => TargetFamily.reindex (TargetFamily.backOne X) (surround.base («z»:=z) (r:=r))

theorem Data.provision_gap (hR : ∀ᶠ x in m,r x ≤ R*|v x|^(k+3)) :
    (X').MotionGap Y ((X').heightPow k) := by
  have he : (Y).place = Prod.snd := ha.disc_place hb v hr
  have ht : ∀ᶠ a in surround m z r,r a.1 ≤ R * ‖(X').heightPow k a‖ := by
    filter_upwards [surround.base.eventually hR] with a ha
    change r a.1 ≤ R*‖|(P.atHeight v a.1).im|^(k+3)‖
    rwa [atHeight,point_im,Real.norm_of_nonneg (by positivity)]
  refine ⟨rfl,IsBigO.of_bound R ?_,fun j hj => IsBigO.of_bound R ?_,fun j hj => IsBigO.of_bound R ?_⟩
  · filter_upwards [surround.here,ht] with a hu hv
    rw [Pi.sub_apply,he,← dist_eq_norm]
    exact hu.trans hv
  · filter_upwards [ha.provision_flip (d:=d) hg hs hp hi hb hv hr hj,ht] with a hu hv
    rw [he]
    exact hu.1.trans hv
  filter_upwards [ha.provision_flip (d:=d) hg hs hp hi hb hv hr hj,ht] with a hu hv
  rw [he]
  exact hu.2.trans hv

end Hilbert16.Flags.Layout.ArcCenters
