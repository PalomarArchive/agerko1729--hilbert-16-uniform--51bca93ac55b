module

public import Hilbert16.Transfer.Slopes.Turn
public import Hilbert16.Transfer.Annular.Small
public import Hilbert16.Flags.FlankAnnulus
public import Hilbert16.Flags.SideRates

@[expose] public section

/-! Shared estimates on a fixed collar and near the side. -/

noncomputable section

namespace Hilbert16.Flags.Layout.Moving

open Set Filter Topology Gluing

variable {α : Type*} {β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}

variable {u : Filter (β × ℂ)}

structure Border (i : Fin (n+1)) (u : Filter (β × ℂ)) : Prop where
  annulus : u ≤ T.points 0 (T.annulus i)
  collar : ∀ᶠ x in u, ∃ ε ∈ Icc (0:ℝ) 1, x.2 ∈ T.collar i ε x.1
  narrow : ∀ {δ : ℝ}, 0 < δ → ∀ᶠ x in u, T.re i x ≤ δ*T.modulus i x

lemma collar_border [m.NeBot] (i) (he : ε ∈ Ioc (0:ℝ) 1) : T.Border i (T.points 0 (T.collar i ε)) :=
  ⟨T.collar_annulus i 0 he,(T.here _ _).mono fun _ hx => ⟨ε,⟨he.1.le,he.2⟩,hx.1⟩,T.collar_narrow i 0 he⟩

lemma flank_border [m.NeBot] (i k) : T.Border i (T.flank i k) := by
  refine ⟨(T.flank_annulus i k).trans (T.later (Nat.zero_le k)),?_,T.flank_narrow i k⟩
  refine ⟨1,one_pos,?_⟩
  filter_upwards [T.here _ _] with x hx hv
  let D := T.D x.1
  have he := D.zone_sector i hx.1
  have hh : 0 ≤ D.margin i x.2 := mul_nonneg (D.rate_pos i he.1).le (Real.cos_nonneg_of_mem_Icc (abs_le.mp he.2.2))
  refine ⟨D.margin i x.2,⟨hh,hv.le⟩,he.2.1,he.2.2,?_,?_⟩ <;> unfold TestPath.margin at * <;> linarith

variable {T} (hb : T.Border i u)
include hb

lemma Border.zone : u ≤ T.points 0 (T.zone i) := hb.annulus.trans (T.annulus_zone _ _)

lemma Border.broad : ∀ᶠ x in u, 1/4 ≤ (T.D x.1).breadth i x.2 := by
  filter_upwards [hb.collar,(T.here _ _).filter_mono hb.zone] with x hx hu
  obtain ⟨_,he,hx⟩ := hx
  exact (T.D x.1).collar_breadth ((T.back _ _).le.trans hu.2) he.2 hx

lemma Border.height (N : ℕ) (hd : 0 < δ) : ∀ᶠ x in u, 1 ≤ |x.2.im|^N * Real.exp (δ*T.re i x) := by
  filter_upwards [(T.height_bound _ _ N hd).filter_mono hb.zone,hb.broad] with x hx hv
  exact hx (by linarith)

lemma Border.small {v : β × ℂ → ℝ} (h : T.PoleSmall i v) (hd : 0 < δ) :
    ∀ᶠ x in u, |v x| ≤ Real.exp (δ*T.re i x) := by
  obtain ⟨N,h⟩ := h
  filter_upwards [(h _ (half_pos hd)).filter_mono hb.annulus,hb.height N (half_pos hd)] with x hx hh
  refine (spend_height (abs_nonneg _) hh hx).trans_eq ?_
  rw [← add_mul,add_halves]

lemma Border.turn (hj : j < i) (H : ℝ) : ∀ᶠ x in u, H*T.cosine i x ≤ T.cosine j x := by
  filter_upwards [hb.collar,(T.here _ _).filter_mono hb.zone,
    ((T.speed_gap hj 0 _).eventually_ge_atTop (32*|H|)).filter_mono hb.zone] with x hc hx hg
  obtain ⟨ε,he,hc⟩ := hc
  have hu := (T.back _ _).le.trans hx.2
  let D := T.D x.1
  have hp := (D.strip i x.2 ⟨hu,hc.1,hc.2.1⟩).phases j hj
  have h₁ : T.speed i x*T.cosine i x + (T.speed i x - T.speed j x) ≤ 16*T.speed i x*T.cosine j x := hp.lower
  have h₂ : T.speed i x*T.cosine i x ≤ 3/2*ε := hc.2.2.2
  have h₃ : 2/3*ε ≤ T.speed i x*T.cosine i x := hc.2.2.1
  have hv : 0 < T.speed i x := D.rate_pos i hu
  have hi : 0 ≤ T.speed i x*T.cosine i x := by linarith [he.1]
  have hh : T.speed i x*T.cosine i x ≤ 2 := by linarith [he.2]
  apply le_of_mul_le_mul_left _ hv
  change 32*|H| ≤ T.speed i x-T.speed j x at hg
  linarith only [h₁,hg,hi,mul_le_mul (le_abs_self H) hh hi (abs_nonneg H)]

end Hilbert16.Flags.Layout.Moving

