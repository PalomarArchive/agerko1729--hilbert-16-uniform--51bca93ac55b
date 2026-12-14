module

public import Hilbert16.Flags.Growth

@[expose] public section

/-! # Stability under bounded changes of the backgrounds -/

open Filter Asymptotics Function
open scoped Topology

noncomputable section

namespace Hilbert16.Flags.Layout

variable {α β : Type*} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
  {g : Filter β} {a : β → α} {i : Fin (n+1)}

/-- Re-evaluation through the triangular relations at the anchor.
The source filter may include arbitrary choices in a bounded box. -/
def perturb (ha : Tendsto a g l) (b : Fin (n+1) → β → ℝ)
    (hb : ∀ i, L.dep i → b i =O[g] (fun _ => (1:ℝ))) : L.Ray g where
  anchor := a
  far := .inl ha
  height _ := 0
  backstep := 0
  lower := by simp
  test x i _ := b i x
  real _ _ _ := rfl
  bounded := hb

theorem perturb_free [l.NeBot] (ha : Tendsto a g l) (b : Fin (n+1) → β → ℝ)
    (hb : ∀ i, L.dep i → b i =O[g] (fun _ => (1:ℝ))) (hi : ¬ L.dep i) :
    (L.perturb ha b hb).Z i =ᶠ[g] L.scale i ∘ a := by
  filter_upwards [ha.eventually L.eventually_ready,ha.eventually ((L.grows i).eventually_gt_atTop 0)]
    with x hr hx
  let A := fun i (_ : ℂ) => (L.background i (a x) : ℂ)
  have he := L.path_anchor (b := A) hr (fun _ _ => rfl) i
  have hh := (L.free_path_independent (a x) (fun i _ => (b i x:ℂ)) A 0 hi).trans he
  change Real.exp (L.path (a x) (fun i _ => (b i x:ℂ)) i (0:ℝ)).re = _
  rw [Complex.ofReal_zero,hh,Complex.ofReal_re]
  exact Real.exp_log hx

theorem perturb_dep (ha : Tendsto a g l) (b : Fin (n+1) → β → ℝ)
    (hb : ∀ i, L.dep i → b i =O[g] (fun _ => (1:ℝ))) (hi : L.dep i) :
    let R := L.perturb ha b hb
    R.F i = (∑ j, L.coeff i j • R.Z j) + b i :=
  (L.perturb ha b hb).eq_dep hi

variable {L} [l.NeBot] (R : L.Ray g)

/-- Lemma 4.7. This holds on the entire forward ray, in
particular for `perturb` with the free scales held fixed. -/
theorem Ray.affine_dominance (c : Fin (n+1) → ℝ) (b : β → ℝ)
    (hb : b =O[g] (fun _ => (1:ℝ))) (hi : c i ≠ 0) (hc : ∀ j > i, c j = 0) :
    let z := (∑ j, c j • R.Z j) + b
    Tendsto (fun a => z a / R.Z i a) g (𝓝 (c i)) ∧ ∀ᶠ a in g, 0 < c i * z a := by
  let z := (∑ j, c j • R.Z j) + b
  have hr : (z - c i • R.Z i) =o[g] R.Z i := by
    refine dominant_sum (littleO_of_bounded hb (R.Z_grows _)) fun j hj hn => ?_
    exact R.Z_separated ((lt_or_gt_of_ne hj).resolve_right (fun h => hn (hc j h)))
  have ht := ratio_of_remainder (R.Z_grows _) hr
  refine ⟨ht,?_⟩
  have hh := (ht.const_mul (c i)).eventually (lt_mem_nhds (mul_self_pos.mpr hi))
  filter_upwards [hh] with a ha
  rw [← mul_div_assoc] at ha
  exact (div_pos_iff_of_pos_right (Real.exp_pos _)).mp ha

end Hilbert16.Flags.Layout
