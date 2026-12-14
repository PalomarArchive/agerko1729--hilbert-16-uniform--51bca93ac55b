module

public import Hilbert16.Transfer.Relative.Cutoff

@[expose] public section

/-! Concentration of a smooth row and all-order extraction
at the first child of the turning scale. -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace SmallSlope
variable {r i : Fin (n+1)} {V : L.View bg J r} {I : Type*} {M : Cluster.Letters I}
  {F : Cluster.Family M J} (P : SmallSlope V F)
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}
open Cluster (PhaseLimit)
open Cluster.Residue (Grid)
variable {t : Fin (n+1)}


open Moving
variable {q : Fin (n+1)} {a b : ℕ}

open Relative
variable {S : ℂ × Y → ℂ} {G : ℕ → Y → ℂ}

open Gevrey
variable {δ B' d : ℝ}

variable {H : ℕ → Point n Y → ℂ} {C K' : ℝ}


def Collected (i : Fin (n+1)) (W : Point n Y → ℂ) (H : ℕ → Point n Y → ℂ) := 
  (∀ d, ∀ᶠ N : ℕ in atTop, Expansion.Estimate (L.sideFilter bg J i) (height i)
    (W - ∑ k ∈ Finset.range N,H k) d) ∧
  ∀ {β : Type} {m : Filter β} [m.NeBot] {A B U p : ℝ} (T : L.Moving m A B U p)
    {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord → P.SafeBook A →
    ∀ ε ∈ Ioc (0:ℝ) 1, ∀ d : ℝ, ∀ᶠ N : ℕ in atTop, Expansion.Estimate (T.points 0 (T.collar i ε)) (T.re i)
      (T.eval ord W - ∑ k ∈ Finset.range N,T.eval ord (H k)) d

variable {P} (ht : P.Saturated t) (hi : L.child t ≤ i) (hu : i < t)
  (hp : P.Coefficients t i H C K') (hd : 0 < δ) (hc : 0 ≤ C) (hk : 0 ≤ K') (hs : K'*δ ≤ 1/4)
include ht hi hu hp hd hc hk hs

lemma Saturated.limit_cutoff {g : Y → ℂ} (hf : P.Converges i (H 0) g) :
    P.Converges i (cutoff t δ H) g := by
  intro β m _ A B U p T ord K h hA k h₀ y hy ho
  have he := (ht.fixed_cutoff hi hu hp hd hc hk hs h hA 1).filter_mono h₀
  simp only [Finset.sum_range_one,pow_one] at he
  have hh := (T.modulus_large ht.dep hi hu 0).mono_left (h₀.trans (T.annulus_zone _ _))
  have hz := squeeze_zero_norm' he (hh.const_div_atTop _)
  simpa only [sub_add_cancel,zero_add] using hz.add (hf T h hA h₀ hy ho)

omit hi hu hp in
lemma Saturated.collect_cutoff (hp : P.Coefficients t (L.child t) H C K') :
    P.Collected (L.child t) (cutoff t δ H) H := by
  refine ⟨?_,?_⟩
  · intro d
    let i := L.child t
    have h₀ : 0 < L.coeff t i := L.coeff_pos ht.dep
    filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const (half_pos h₀)).eventually_ge_atTop d] with N hN
    let B' := 2*major C K' N
    have hw : ∀ᶠ w in L.sideFilter bg J i,
        ‖(cutoff t δ H - ∑ k ∈ Finset.range N,H k) w‖ ≤ B'/‖coord t w‖^N := by
      refine ⟨0,?_⟩
      filter_upwards [P.safeBook] with A ha β m _ B U p T ord K h
      filter_upwards [(ht.fixed_cutoff le_rfl (L.child_lt ht.dep) hp hd hc hk hs h ha N).filter_mono
        (T.flank_annulus i 0)] with x hx
      rw [T.modulus_eq,Finset.sum_apply] at hx
      simp only [Pi.sub_apply,Finset.sum_apply]
      exact hx
    refine ⟨B',?_⟩
    filter_upwards [hw,L.side_faster bg ht.dep le_rfl (V.analytic t).continuousOn (half_pos h₀),
      (L.side_large bg J i le_rfl).eventually_ge_atTop 0] with x hx hl hr
    refine hx.trans ?_
    rw [Real.exp_sub]
    refine div_le_div₀ (Real.exp_pos _).le (by linarith [Real.add_one_le_exp B']) (Real.exp_pos _) ?_
    refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le hl.1 N)
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    change d * height i x ≤ N * ((L.coeff t i - L.coeff t i/2) * height i x)
    linarith only [mul_le_mul_of_nonneg_right hN hr]
  intro β m _ A B U p T ord K h hA ε he d
  let i := L.child t
  have hM : 0 < T.M := by
    obtain ⟨u⟩ := Filter.nonempty_of_neBot m
    rw [← (T.common u).1]; exact (T.D u).fixed.pos
  have hb := (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity : 0 < 8/T.M)).eventually_ge_atTop d
  filter_upwards [hb] with N hN
  let B' := 2*major C K' N
  let h₀ := T.collar_zone i 0 he
  refine ⟨B',?_⟩
  filter_upwards [(ht.fixed_cutoff le_rfl (L.child_lt ht.dep) hp hd hc hk hs h hA N).filter_mono (T.collar_annulus _ _ he),
    (T.child_lower ht.dep 0).filter_mono h₀,((T.re_large i 0).eventually_ge_atTop 0).filter_mono h₀]
    with x ht hl hx
  refine ht.trans ?_
  change B'/Real.exp (T.logScale t x).re^N ≤ Real.exp (B'-d*T.re i x)
  rw [Real.exp_sub,← Real.exp_nat_mul]
  refine div_le_div₀ (Real.exp_pos _).le (by linarith [Real.add_one_le_exp B']) (Real.exp_pos _) ?_
  rw [Real.exp_le_exp]
  exact (mul_le_mul_of_nonneg_right hN hx).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))

end SmallSlope
end Hilbert16.Flags.Layout
