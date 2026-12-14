module

public import Hilbert16.Transfer.Tree.Lateral

@[expose] public section

/-! The lateral argument can be read at any scale in its first sector. -/

noncomputable section
open Filter Set Topology
namespace Hilbert16.Transfer.Tree
variable {n : ℕ} {Y : Type} [TopologicalSpace Y] {x : Point n Y}

theorem sign_local (h : (x.1 0).im ≠ 0) : sign =ᶠ[𝓝 x] fun _ => sign x := by
  have ht : Continuous (fun x : Point n Y => (x.1 0).im) := by fun_prop
  rcases lt_or_gt_of_ne h with h|h
  · filter_upwards [(ht.tendsto x).eventually (eventually_lt_nhds h)] with w hw
    simp [sign,h.not_ge,hw.not_ge]
  filter_upwards [(ht.tendsto x).eventually (eventually_gt_nhds h)] with w hw
  simp [sign,h.le,hw.le]

end Hilbert16.Transfer.Tree

namespace Hilbert16.Flags.Layout.TestPath
open Complex
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  (D : L.TestPath a b A B U p drift) {i : Fin (n+1)} {z : ℂ}

theorem Z_sign (h : z ∈ D.sector i) :
    (0 ≤ (D.Z i z).im ↔ 0 ≤ z.im) ∧ ((D.Z i z).im = 0 ↔ z.im = 0) := by
  obtain ⟨hu,hv,ha⟩ := h
  have hg := D.shape i
  have ht := (hg.at_height hu).turn
  have hb : |z.im| ≤ 2 / L.rate a b i z.re := (le_div_iff₀ (D.rate_pos _ hu)).mpr hv
  by_cases hz : z.im = 0
  · have he : z = (z.re:ℂ) := Complex.ext rfl hz
    have hd : (D.Z i z).im = 0 := by rw [he,Z,D.ray i _ hu]; simp
    simp [hd,hz]
  have hh := ht.mono ⟨le_rfl,(abs_nonneg _).trans hb⟩ ⟨abs_nonneg _,hb⟩ (abs_pos.mpr hz)
  rw [ht.center] at hh
  change 0 < L.phase a b i z.re |z.im| at hh
  have hE : (D.Z i z).im = Real.exp (L.path a b i z).re * Real.sin (L.path a b i z).im :=
    Complex.exp_im _
  rcases lt_or_gt_of_ne hz with hz|hz
  · have hm : (L.path a b i z).im < 0 := by
      rw [abs_of_neg hz,Layout.phase,point_neg,L.path_conj a (hg.symmetric _ (by linarith) _ hb),conj_im,
        point_re_im] at hh
      exact neg_pos.mp hh
    have hs := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hm)
      (by linarith [neg_le_abs (L.path a b i z).im,Real.pi_pos])
    rw [Real.sin_neg] at hs
    have hn : (D.Z i z).im < 0 := by
      rw [hE]; exact mul_neg_of_pos_of_neg (Real.exp_pos _) (neg_pos.mp hs)
    simp [hn.not_ge,hn.ne,hz.not_ge,hz.ne]
  rw [abs_of_pos hz,Layout.phase,point_re_im] at hh
  have hn : 0 < (D.Z i z).im := by
    rw [hE]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hh
      (by linarith [le_abs_self (L.path a b i z).im,Real.pi_pos]))
  simp [hn.le,hn.ne',hz.le,hz.ne']

end Hilbert16.Flags.Layout.TestPath

namespace Hilbert16.Flags.Layout.Moving
open Transfer
variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)

theorem Z_sign (i : Fin (n+1)) (k : ℕ) : ∀ᶠ x in T.points k (T.sector i),
    (0 ≤ (T.Z i x).im ↔ 0 ≤ x.2.im) ∧ ((T.Z i x).im = 0 ↔ x.2.im = 0) :=
  (T.here _ _).mono fun x hx => (T.D x.1).Z_sign hx.1

theorem sign_eq [m.NeBot] (i : Fin (n+1)) (k : ℕ) : ∀ᶠ x in T.points k (T.zone i),
    decide (0 ≤ (T.Z 0 x).im) = decide (0 ≤ (T.Z i x).im) := by
  filter_upwards [(T.Z_sign 0 k).filter_mono ((T.zone_le (Fin.zero_le i) k).trans (T.sectors k 0)),
    (T.Z_sign i k).filter_mono (T.sectors k i)] with x hx hy
  simp only [hx.1,hy.1]

end Hilbert16.Flags.Layout.Moving
