module

public import Hilbert16.Realization.Moving.Leaf
public import Hilbert16.Elimination.Weights

@[expose] public section

/-! Specialization to the independent ordinary targets of an
elimination box. Exponent vectors list the fastest scale first.
The projection lets a test be defined on an eventual subset. -/

noncomputable section

namespace Hilbert16.Flags.Layout.Moving

open Set Filter Topology Gluing

variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}

open Elimination

variable {X : Box} (S : Scales X (n+1)) (v : Exponent (n+1)) {x : β} {u : ℝ} {q : X.X × X.Y}

def coefficients (v : Exponent (n+1)) (i : Fin (n+1)) := ofLex v i.rev

lemma factors_match (hu : -B ≤ u) (hs : ∀ i, (T.D x).scale i u = S.Z i.rev q) :
    T.factors (coefficients v) (Fin.last n) (x,u) = (S.monomial v q : ℂ)⁻¹ := by
  have ht : Finset.Iic (Fin.last n) = Finset.univ := by ext j; simp [Fin.le_last]
  have he (i : Fin (n+1)) : Expansion.weight (T.Z i) (coefficients v i) (x,u) =
      (Real.exp (ofLex v i.rev * S.Z i.rev q) : ℂ) := by
    change Expansion.weight ((T.D x).Z i) (ofLex v i.rev) u = _
    rw [(T.D x).weight_ray _ _ hu,hs]
  rw [factors,ht]
  simp_rw [he]
  have hp := Equiv.prod_comp Fin.revPerm (fun j : Fin (n+1) => (Real.exp (ofLex v j * S.Z j q) : ℂ))
  change (∏ j : Fin (n+1), (Real.exp (ofLex v j.rev * S.Z j.rev q) : ℂ)) = _ at hp
  rw [hp,Scales.monomial,Real.exp_neg,Complex.ofReal_inv,inv_inv]
  simp [Scales.charge,Real.exp_sum]

variable {T S v} {Y : Type} [Zero Y] {R : β → TestPath.Bands Y}
  {c : ℝ} {c' : ℂ} {d : ℕ} {g : X.Scalar} {y : X.Y} {π : β → X.X × X.Y}

theorem Leaf.target [Driven drift] [m.NeBot] (hl : T.Leaf R (coefficients v) c c' (Fin.last n) [] d) (h : T.Expands R)
    (hv : ∀ᶠ x in m, (R x).admissible []) (hg : T.Regular (Fin.last n) 0 (T.zone (Fin.last n)) (raw R []))
    (u : β → ℝ) (hu : ∀ᶠ x in m, T.stage d x ≤ u x) (hπ : X.free ×ˢ 𝓝 y ≤ map π m)
    (hs : ∀ᶠ x in m, ∀ i, (T.D x).scale i (u x) = S.Z i.rev (π x))
    (hf : ∀ᶠ x in m, (R x).band [] (u x) = g (π x)) :
    (c:ℂ) = c' ∧ Tendsto (S.normalize v g) (X.free ×ˢ 𝓝 y) (𝓝 c) := by
  obtain ⟨he,ht⟩ := hl.limit h hv hg u hu
  have ha : Tendsto (fun x => (S.normalize v g (π x) : ℂ)) m (𝓝 (c:ℂ)) := by
    refine ht.congr' ?_
    filter_upwards [hs,hf,hu] with x hs hf hu
    rw [T.factors_match S v ((T.back _ _).le.trans hu) hs,hf]
    simp [Scales.normalize,div_eq_mul_inv,mul_comm]
  have hb : Tendsto (S.normalize v g ∘ π) m (𝓝 c) := Complex.continuous_re.continuousAt.tendsto.comp ha
  exact ⟨he,(tendsto_map'_iff.mpr hb).mono_left hπ⟩

end Hilbert16.Flags.Layout.Moving
