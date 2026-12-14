module

public import Hilbert16.Interior.SectorCharge

@[expose] public section

/-! # Indexing asymptotic expansions by a single positive exponential -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace Canvas
variable {β : Type} {m : Filter β} {T : L.Moving m A B U p} {ord : β × ℂ → Y}
    {i : Fin (n+1)} {edge : Filter (β × ℂ)} {W : β × ℂ → ℂ}
    {γ C d : ℝ} {c : Fin (n+1) → ℝ} (hc : Head c i) {P : L.Canvas bg J}
open Moving

lemma border_exp (h : T.Border i edge) (hp : 0 < γ)
    (he : ∀ᶠ x in edge,‖W x‖ ≤ C*Real.exp (-γ*T.modulus i x)) : Expansion.Estimate edge (T.re i) W d := by
  let a := |d|+1
  have ha : 0 < a := by unfold a; positivity
  refine ⟨C,?_⟩
  filter_upwards [he,h.narrow (div_pos hp ha),((T.re_large i 0).eventually_ge_atTop 0).filter_mono h.zone] with x hx hv hn
  rw [div_mul_eq_mul_div,le_div_iff₀ ha] at hv
  have hh : d*T.re i x ≤ γ*T.modulus i x :=
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) hn).trans (by linarith)
  rw [sub_eq_add_neg,Real.exp_add]
  exact hx.trans (mul_le_mul (by linarith [Real.add_one_le_exp C]) (Real.exp_le_exp.mpr (by linarith))
    (Real.exp_pos _).le (Real.exp_pos _).le)

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
lemma Ready.estimate (hc : Head c i) (hr : P.Ready c) (hA : P.SafeBook A) (h : T.Border i edge) {N : ℕ}
    (hn : d ≤ N*(c i/2)) (hb : ∀ᶠ x in edge,‖W x‖ ≤ C*‖T.eval ord (weighted c) x‖^N) :
    Expansion.Estimate edge (T.re i) W d := by
  refine ⟨C,?_⟩
  filter_upwards [hb,(Ready.bound hc hr hA (ord:=ord)).filter_mono h.zone,
    ((T.re_large i 0).eventually_ge_atTop 0).filter_mono h.zone] with x hb hx ht
  have he := pow_le_pow_left₀ (norm_nonneg _) hx N
  rw [← Real.exp_nat_mul] at he
  rw [sub_eq_add_neg,Real.exp_add]
  exact hb.trans (mul_le_mul (by linarith [Real.add_one_le_exp C])
    (he.trans (Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right hn ht]))) (by positivity) (Real.exp_pos _).le)

variable (P) (W : Point n Y → ℂ) (H : ℕ → Point n Y → ℂ)

def partialRead (N : ℕ) (c : Fin (n+1) → ℝ) (H : ℕ → Point n Y → ℂ) (x : Point n Y) :=
  ∑ j ∈ Finset.range N,weighted c x ^ j * H j x

def Approx (i : Fin (n+1)) (c : Fin (n+1) → ℝ) :=
  ∀ (d:ℝ) (N : ℕ), d < N*(c i/2) → 0 < N →
  ∀ {β : Type} {m : Filter β} [m.NeBot] {A B U p : ℝ} (T : L.Moving m A B U p)
    {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord → P.SafeBook A →
    ∀ {edge : Filter (β × ℂ)}, T.Border i edge →
      Expansion.Estimate edge (T.re i) (T.eval ord W - T.eval ord (partialRead N c H)) d

variable {P W H}
theorem Approx.release (h : P.Approx W H i c) :
    P.Releases (charges hc) (fun j => liftWeight i ((j:ℝ) • c)*H j) i W := by
  intro d
  obtain ⟨N,hN,hn⟩ := (((tendsto_natCast_atTop_atTop.atTop_mul_const (half_pos hc.1)).eventually_gt_atTop d).and
    (eventually_gt_atTop 0)).exists
  refine ⟨Finset.range N,?_,?_⟩
  · intro j hj
    have hz := ((charges hc).mem_cut d j).mp hj
    rw [charge_rate] at hz
    refine Finset.mem_range.mpr (Nat.cast_lt.mp (lt_of_mul_lt_mul_right (?_ : (j:ℝ)*c i < N*c i) hc.1.le))
    linarith [mul_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N) hc.1.le]
  intro β m _ A B U p T ord K hi hs edge he
  have hv : T.eval ord (partialRead N c H) = ∑ j ∈ Finset.range N,
      Expansion.weight (T.Z i) (-(charges hc).rate j) * T.eval ord (liftWeight i ((j:ℝ) • c)*H j) := by
    funext x
    rw [Finset.sum_apply]
    change (∑ j ∈ Finset.range N,T.eval ord (weighted c) x ^j * T.eval ord (H j) x) = _
    apply Finset.sum_congr rfl
    intro j hj
    rw [power_weight hc,mul_assoc]
    rfl
  rw [← hv]
  exact h d N hN hn T hi hs he

variable [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] {g : Y → ℂ} {o : Prop}
include hc
theorem Approx.supports (h : P.Approx W H i c) (hv : P.Valid i W) (hu : P.Frozen i W) (hl : o → P.Converges i W g)
    (hf : ∀ j, P.Supports (H j) i.isLt.le (j=0 ∧ o) g) : P.Supports W i.isLt o g := by
  have h₀ : (charges hc).rate 0 = 0 := by simp [charge_rate]
  have h₁ j : 0 ≤ (charges hc).rate j := by rw [charge_rate]; exact mul_nonneg (Nat.cast_nonneg _) hc.1.le
  exact supports_index 0 h₀ h₁ hv hu hl (Approx.release hc h) (fun j => (hf j).weight c)

end Canvas
end Hilbert16.Flags.Layout
