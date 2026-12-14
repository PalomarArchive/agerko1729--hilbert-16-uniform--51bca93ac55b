module

public import Hilbert16.Transfer.Slopes.Row
public import Hilbert16.Transfer.Tree.Annulus

@[expose] public section

/-! A background on the fixed strip has imaginary part
bounded by a constant times the vertical displacement. -/

noncomputable section

namespace Hilbert16.Flags.Layout

open Set Filter Topology

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  (D : L.TestPath a b A B U p) {i j : Fin (n+1)} {z : ℂ} {ε : ℝ}
open Metric Complex
variable {M : ℝ}

lemma Holo.imaginary (h : L.Holo B M b) (hd : L.dep i) (hu : -B ≤ z.re) (hv : |z.im| < 1) :
    |(b i z).im| ≤ M * |z.im| := by
  have he : ‖z-(z.re:ℂ)‖ = |z.im| := by
    rw [show z-(z.re:ℂ) = z.im*I from sub_eq_iff_eq_add'.mpr (re_add_im z).symm]; simp
  have hs : closedBall (z.re:ℂ) |z.im| ⊆ window B := by
    intro w hw
    have hg : ‖w-(z.re:ℂ)‖ < 1 := (by simpa only [mem_closedBall,dist_eq_norm] using hw : ‖w-(z.re:ℂ)‖ ≤ |z.im|).trans_lt hv
    have hi := (abs_im_le_norm (w-(z.re:ℂ))).trans_lt hg
    have hr := (abs_re_le_norm (w-(z.re:ℂ))).trans_lt hg
    rw [sub_re,ofReal_re,abs_lt] at hr
    exact ⟨by linarith [hr.1],by simpa using hi⟩
  have hh := (convex_closedBall (z.re:ℂ) |z.im|).norm_image_sub_le_of_norm_deriv_le
    (fun w hw => (h.analytic w (hs hw) i hd).differentiableAt) (fun w hw => h.rate w (hs hw) i hd)
    (mem_closedBall_self (abs_nonneg _)) (show z ∈ closedBall (z.re:ℂ) |z.im| by simp [dist_eq_norm,he])
  rw [he] at hh
  simpa only [sub_im,h.real (real_mem_window hu) i hd,sub_zero] using (abs_im_le_norm _).trans hh

lemma TestPath.height_lt (h : z ∈ D.sector i) : |z.im| < 1 := by
  have hv := D.rates i _ h.1
  have ht : 8 ≤ L.rate a b i z.re := by
    change 8 ≤ _root_.deriv (L.realPath a b i) z.re
    linarith [hv.large,hv.lower]
  linarith [h.2.1,mul_le_mul_of_nonneg_left ht (abs_nonneg z.im)]

end Hilbert16.Flags.Layout

namespace Hilbert16.Flags.Layout.Moving

open Set Filter Topology Gluing

variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p)
  {i j : Fin (n+1)} {k : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}


def breadth (i : Fin (n+1)) (x : β × ℂ) := (T.D x.1).breadth i x.2

lemma speed_large (i k O) : Tendsto (T.speed i) (T.points k O) atTop := by
  refine tendsto_atTop_mono' _ ?_ ((T.val_large i k O).atTop_div_const two_pos)
  filter_upwards [T.here _ _] with x hx
  exact ((T.D x.1).logRate i).lower _ ((T.back _ _).le.trans hx.2)

lemma breadth_eq (i x) : T.breadth i x = |x.2.im| * T.speed i x := rfl

lemma phase_range (i k) : ∀ᶠ x in T.points k (T.sector i),
    T.breadth i x/2 ≤ |(T.logScale i x).im| ∧ |(T.logScale i x).im| ≤ 2*T.breadth i x :=
  (T.here _ _).mono fun x hx => ⟨(T.D x.1).phase_lower hx.1,((T.D x.1).strip _ _ hx.1).phase⟩

lemma breadth_pos (hj : i < j) (k) (t : Fin (n+1)) : ∀ᶠ x in T.points k (T.annulus i), 0 < T.breadth t x := by
  filter_upwards [T.here _ _] with x hx
  have hv := hx.1.2 j hj
  change (1:ℝ)/4 ≤ |x.2.im| * T.speed j x at hv
  have ht : 0 < |x.2.im| := (abs_nonneg _).lt_of_ne' (by intro he; rw [he,zero_mul] at hv; norm_num at hv)
  exact mul_pos ht ((T.D x.1).rate_pos t ((T.back _ _).le.trans hx.2))

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {ord : β × ℂ → Y}

variable {T} (h : T.Inputs bg J K ord)
include h

lemma Inputs.imaginary (hi : L.dep i) (t : Fin (n+1)) (he : 0 < ε) :
    ∀ᶠ x in T.points 0 (T.zone 0), |(bg i (ord x)).im| ≤ ε*T.breadth t x := by
  obtain ⟨M,hM⟩ := h.control
  filter_upwards [h.background,(T.anchor 0 _).eventually hM,T.here _ _,
    ((T.speed_large t 0 _).const_mul_atTop he).eventually_ge_atTop M] with x hx hm hz hv
  rw [hx i hi,T.breadth_eq]
  exact (hm.imaginary hi ((T.back _ _).le.trans hz.2)
    ((T.D x.1).height_lt ((T.D x.1).zone_sector _ hz.1))).trans
    ((mul_le_mul_of_nonneg_right hv (abs_nonneg _)).trans_eq (by ring))

end Hilbert16.Flags.Layout.Moving

