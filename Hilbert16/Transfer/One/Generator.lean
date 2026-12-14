module

public import Hilbert16.Transfer.One.Factors

@[expose] public section

/-! The analytic expression and the finite signed shifts
that represent a finite truncation of one released row. -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Generated Filter Topology
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) {i j r : Fin (n+1)} {c : Fin (n+1) → ℝ}

def rowShift (r : Fin (n+1)) (c : Fin (n+1) → ℝ) (γ : ℝ) (v u a : ℕ) :=
  exponent (L.child r) (((v:ℝ)*γ) • c - ((u:ℝ)-(a:ℝ)) • L.coeff r)

lemma rowShift_head (r c γ v u a) : Exponent.head (L.rowShift r c γ v u a) =
    (v:ℝ)*γ*c (L.child r) + ((a:ℝ)-(u:ℝ))*L.coeff r (L.child r) := by
  unfold rowShift exponent Exponent.head
  change (v:ℝ)*γ*c (down _ 0) - ((u:ℝ)-(a:ℝ))*L.coeff r (down _ 0) = _
  rw [down_zero]
  change _*c (L.child r) - _*L.coeff r (L.child r) = _
  ring

lemma shifts_large (hr : L.dep r) (γ : ℝ) (v : ℕ) (d : ℝ) :
    ∀ᶠ a : ℕ in atTop, ∀ u ≤ v, d < Exponent.head (L.rowShift r c γ v u a) := by
  have h := L.coeff_pos hr
  have hs := tendsto_natCast_atTop_atTop.atTop_mul_const h
  filter_upwards [hs.eventually_gt_atTop (d - v*γ*c (L.child r) + v*L.coeff r (L.child r))]
    with a ha u hu
  rw [L.rowShift_head]
  linarith only [ha,mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu : (u:ℝ) ≤ v) h.le]

def generators [l.NeBot] (hr : L.dep r) (hc : ∀ j < r, c j ≠ 0 → L.dep j)
    (γ : ℝ) (v N : ℕ) : Generators ((L.child r).val+1) (Fin (v+1) × Fin N) (Fin (n+1)) where
  shift p := L.rowShift r c γ v p.1 p.2
  step j := exponent (L.child r) (L.relative r c j)
  pos j := L.relative_pos hr hc j

variable {Y : Type*} (b : Fin (n+1) → Y → ℂ) (G : Y → ℂ) (g : Transfer.One.Columns Y)

def rowFn (r : Fin (n+1)) (c : Fin (n+1) → ℝ) (γ ρ : ℝ) (v u a : ℕ)
    (x : Y × (Fin (n+1) → ℂ)) : ℂ :=
  let V := aux r c ρ (fun j => b j x.1) (G x.1) x.2
  Complex.exp (-((v:ℂ)*γ)*G x.1 + ((u:ℂ)-(a:ℂ))*b r x.1) * (V^u * g v u a x.1 / V^a)

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {y : Y} {ρ : ℝ}

lemma analytic_aux (hG : AnalyticAt ℂ G y) (hb : ∀ i, AnalyticAt ℂ (b i) y) :
    AnalyticAt ℂ (fun x : Y × (Fin (n+1) → ℂ) => aux r c ρ (fun j => b j x.1) (G x.1) x.2) (y,0) := by
  let x : Y × (Fin (n+1) → ℂ) := (y,0)
  have h (j) : AnalyticAt ℂ (fun z : Y × (Fin (n+1) → ℂ) => z.2 j) x :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n+1) => ℂ) j).analyticAt _).comp analyticAt_snd
  have hp (j) : AnalyticAt ℂ (fun z : Y × (Fin (n+1) → ℂ) => b j z.1) x := (hb j).comp analyticAt_fst
  exact analyticAt_const.add ((Finset.analyticAt_fun_sum _ fun j _ =>
    (analyticAt_const.mul ((hp j).sub (hp r)).cexp).mul (h j)).add
    (((hp r).neg.cexp.mul (hG.comp analyticAt_fst)).mul (h r)))

lemma analytic_rowFn {γ : ℝ} {v u a : ℕ} (hρ : 0 < ρ) (hG : AnalyticAt ℂ G y)
    (hb : ∀ i, AnalyticAt ℂ (b i) y) (hg : AnalyticAt ℂ (g v u a) y) :
    AnalyticAt ℂ (rowFn b G g r c γ ρ v u a) (y,0) := by
  have h := analytic_aux (r := r) (c := c) (ρ := ρ) b G hG hb
  exact ((analyticAt_const.mul (hG.comp analyticAt_fst)).add
    (analyticAt_const.mul ((hb _).comp analyticAt_fst))).cexp.mul
    (((h.pow u).mul (hg.comp analyticAt_fst)).div (h.pow a) (by simp [hρ.ne']))

end Hilbert16.Flags.Layout

