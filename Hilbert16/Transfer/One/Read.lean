module

public import Hilbert16.Transfer.One.Generator

@[expose] public section

/-! Exact evaluation of the finite model terms on the
surviving flag, before collecting equal exponents. -/

noncomputable section

namespace Hilbert16.Flags.Layout.Moving

open Set Filter Topology Gluing

variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}


open Generated
open Transfer
variable {r : Fin (n+1)} {M C ρ γ : ℝ} {c : Fin (n+1) → ℝ}
  {g : One.Columns (β × ℂ)} {E : ℕ → One.Cutoff ρ} {v u : ℕ}

lemma rowShift_eq (hr : L.dep r) (x : β × ℂ) (v u a : ℕ) :
    character (T.stack (L.child r).isLt) (.ofAdd (L.rowShift r c γ v u a)) x *
        Complex.exp (-((v:ℂ)*γ)*G x + ((u:ℂ)-(a:ℂ))*T.b x.1 r x.2) =
      Expansion.weight (T.layer c (Finset.Iic (L.child r))+G) (-((v:ℝ)*γ)) x *
        (T.Z r x^u / T.Z r x^a) := by
  change Complex.exp (-charge _ (L.rowShift r c γ v u a) x) * _ = _
  rw [rowShift,T.charge_eq,T.layer_sub,T.layer_mul,T.layer_mul,T.child_eq hr le_rfl,
    ← Complex.exp_nat_mul,← Complex.exp_nat_mul,← Complex.exp_sub]
  simp only [Expansion.weight,Pi.add_apply,← Complex.exp_add,Complex.ofReal_neg,
    Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_natCast]
  congr 1
  ring

variable {Y : Type*} {b : Fin (n+1) → Y → ℂ} {a : Y → ℂ} {d : One.Columns Y}
  {y : Y} {x : β × ℂ} [l.NeBot]

lemma read_term (hr : L.dep r) (hc : ∀ j < r, c j ≠ 0 → L.dep j)
    (he : ∀ j, L.dep j → b j y = T.b x.1 j x.2) (ha : a y = G x)
    (hd : d v u k y = g v u k x) :
    character (T.stack (L.child r).isLt) (.ofAdd (L.rowShift r c γ v u k)) x *
      rowFn b a d r c γ ρ v u k (y,T.relativeInput r c x) =
    Expansion.weight (T.layer c (Finset.Iic (L.child r))+G) (-((v:ℝ)*γ)) x *
      (T.action c r ρ G x^u * (g v u k x / T.action c r ρ G x^k)) := by
  dsimp only [rowFn]
  rw [ha,hd,he _ hr,← mul_assoc,T.rowShift_eq hr,T.action_aux hr hc _ x he,mul_pow,mul_pow]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem read_finite (hr : L.dep r) (hc : ∀ j < r, c j ≠ 0 → L.dep j) {N : ℕ}
    (he : ∀ j, L.dep j → b j y = T.b x.1 j x.2) (ha : a y = G x)
    (hd : ∀ u ≤ v, ∀ k < N, d v u k y = g v u k x) :
    (L.generators hr hc γ v N).read (character (T.stack (L.child r).isLt))
      (fun w => rowFn b a d r c γ ρ v w.1 w.2) y x = T.finiteRow c r γ ρ G g v N x := by
  unfold Generators.read
  rw [Fintype.sum_prod_type]
  simp only [finiteRow,One.child,One.row,Pi.mul_apply,Pi.pow_apply,Finset.sum_apply,
    Gevrey.sum,One.Cutoff.term,Finset.mul_sum]
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact T.read_term hr hc he ha (hd _ (Nat.le_of_lt_succ u.isLt) _ k.isLt)

end Hilbert16.Flags.Layout.Moving

