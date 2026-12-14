module

public import Hilbert16.Transfer.Side.Index
public import Hilbert16.Transfer.Side.Border
public import Hilbert16.Flags.SideIncrement

@[expose] public section

/-! Estimates for a coefficient on the side of its parent band. -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical

variable {i r : Fin (n+1)} {q : ℕ} {d : ℝ} {W : Point n Y → ℂ}

lemma side_margin (k : ℕ) {e : ℝ} (hd : d < e)
    (h : ∀ᶠ A in atTop, ∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ} (T : L.Moving m A B U p)
      {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord →
        Expansion.Estimate (T.flank i k) (T.re i) (T.eval ord W) e) : Expansion.Estimate (L.sideFilter bg J i) (height i) W d := by
  refine ⟨0,?_⟩
  refine ⟨k,?_⟩
  filter_upwards [h] with A ha β m _ B U p T ord K h
  obtain ⟨C,hC⟩ := ha T h
  have hr := ((T.re_large i k).mono_left (T.flank_le _ _)).const_mul_atTop (sub_pos.mpr hd)
  filter_upwards [hC,hr.eventually_ge_atTop C] with x hx hu
  exact hx.trans (Real.exp_le_exp.mpr (show C-e*T.re i x ≤ 0-d*T.re i x by linarith))

def SideNext (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) (J : Set Y) (W : Point n Y → ℂ) (q : ℕ) :=
  ∀ (h : q+1 ≤ n+1) (K : Set Y), K ⊆ J → IsCompact K →
    Expansion.Subexponential (L.sideFilter bg K (top h)) (height (top h)) W

lemma SideNext.generated {P I : Type} [Fintype P] [Fintype I] {H : P → Space Y I ℂ → ℂ}
    (h : q ≤ n+1) (a : Generators q P I) (ha : ∀ y ∈ J, ∀ p, AnalyticAt ℂ (H p) (y,0)) :
    L.SideNext bg J (Tree.generated h a H).root q :=
  fun u _ hk hc => side_child_generated u a (fun _ hy => ha _ (hk hy)) hc

lemma SideNext.mul {Z : Point n Y → ℂ} (h : L.SideNext bg J W q) (g : L.SideNext bg J Z q) :
    L.SideNext bg J (W*Z) q := by
  intro u K hk hc d hd
  have he := (h u K hk hc _ (half_pos hd)).mul (g u K hk hc _ (half_pos hd))
  rwa [← neg_add,add_halves] at he

lemma SideNext.sum {I : Type} (s : Finset I) {Z : I → Point n Y → ℂ}
    (h : ∀ j ∈ s, L.SideNext bg J (Z j) q) : L.SideNext bg J (∑ j ∈ s,Z j) q :=
  fun u K hk hc d hd => .sum fun j hj => h j hj u K hk hc d hd

lemma side_next_small (h : ∀ᶠ A in atTop, ∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ} (T : L.Moving m A B U p)
      {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord → T.PoleSmall i (fun x => ‖T.eval ord W x‖)) :
    L.SideNext bg J W (i.val+1) := by
  intro u K hk _ d hd
  let z := top u
  have he : prev z = i := rfl
  have hi : i < z := Nat.lt_succ_self _
  refine ⟨0,?_⟩
  have ht := (L.side_separated bg K z hi le_rfl).bound one_pos
  have hb : ∀ᶠ w in L.sideFilter bg K z, ‖W w‖ ≤ Real.exp (d/2*height i w + d/2*height z w) := by
    refine ⟨0,?_⟩
    filter_upwards [h] with A ha β m _ B U p T ord V hx
    obtain ⟨N,hN⟩ := ha T (hx.mono hk)
    have ho := (T.flank_rim_all z 0).trans (T.rim_annulus z 0)
    rw [he] at ho
    filter_upwards [(hN _ (half_pos hd)).filter_mono ho,(T.flank_border z 0).height N (half_pos hd)] with x hx hz
    rw [abs_norm] at hx
    exact Moving.spend_height (norm_nonneg _) hz hx
  filter_upwards [ht,hb,(L.side_large bg K z le_rfl).eventually_ge_atTop 0] with x hx hb hz
  rw [one_mul,Real.norm_of_nonneg hz,Real.norm_eq_abs] at hx
  exact hb.trans (Real.exp_le_exp.mpr (by change _ ≤ 0 - -d * height z x
                                          linarith [mul_le_mul_of_nonneg_left ((le_abs_self _).trans hx) hd.le]))

end Hilbert16.Flags.Layout

