module

public import Hilbert16.Flags.Intrinsic.MirrorSeries
public import Hilbert16.Flags.FrozenAt

@[expose] public section

/-! Reflection preserves the full jet budget, including
the order-dependent compensated remainder. -/

noncomputable section
open Function Set Filter Topology
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer
variable {α ι : Type} {l : Filter α} {f : Frame α} {n N : ℕ} {L : Layout f l n}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {i j : Fin (n+1)}
  {S : RowFormula n (ι→ℂ)} {F : Point n (ι→ℂ) → ℂ} {z : Point n (ι→ℂ)}
  {r C v : ℝ}

@[simp] lemma lowerPoint_star (i : Fin (n+1)) (z : Point n (ι→ℂ)) :
    lowerPoint i (star z) = star (lowerPoint i z) := by
  refine Prod.ext ?_ rfl
  funext j
  change (if j ≤ i then star (z.1 j) else 0) = star (if j ≤ i then z.1 j else 0)
  split <;> simp

@[simp] lemma compensated_star (j : Fin (n+1)) (s) (z : Point n (ι→ℂ)) :
    compensated j s (star z) = compensated j s z := by
  cases s <;> simp [compensated]

@[simp] lemma jetPrice_star (i : Fin (n+1)) (z : Point n (ι→ℂ)) (t : ℂ) (C) :
    jetPrice i (star z) (conj t) C = jetPrice i z t C := by simp [jetPrice,costHeight]

lemma JetDamped.unstar (h : L.JetDamped i (star z) r v) : L.JetDamped i z r v := by
  cases h with
  | zero => exact .zero
  | cutoff j s hd ha hl hs hb => exact .cutoff j s hd ha hl hs (by rwa [compensated_star] at hb)

lemma Balanced.reflect (h : L.Balanced bg z)
    (hs : ∀ j,L.dep j → bg j (star z.2)=star (bg j z.2)) : L.Balanced bg (star z) := by
  intro j hj
  change conj (z.1 j) = Complex.exp ((∑ k,(L.coeff j k:ℂ)*conj (z.1 k))+bg j (star z.2))
  rw [h j hj,hs j hj,← Complex.exp_conj,map_add,map_sum]
  simp

def RowFormula.reflect (S : RowFormula n (ι→ℂ)) : RowFormula n (ι→ℂ) :=
  ⟨star ∘ S.live ∘ star,fun z => star ∘ S.frozen (star z) ∘ star⟩

variable [Fintype ι]
lemma jetSize_star (F : Point n (ι→ℂ) → ℂ) (N) (z) :
    jetSize N (star ∘ F ∘ star) z = jetSize N F (star z) := by
  let A : Point n (ι→ℂ) ≃ₗᵢ[ℝ] Point n (ι→ℂ) := starₗᵢ ℝ
  let B : ℂ ≃ₗᵢ[ℝ] ℂ := starₗᵢ ℝ
  unfold jetSize
  refine Finset.sum_congr rfl fun k _ => ?_
  change ‖iteratedFDeriv ℝ k (B ∘ F ∘ A) z‖ = ‖iteratedFDeriv ℝ k F (A z)‖
  rw [LinearIsometryEquiv.norm_iteratedFDeriv_comp_left,LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]

theorem FrozenAt.reflect (h : L.FrozenAt bg i F S N r C (star z))
    (hs : ∀ᶠ u in 𝓝 z.2,∀ j,L.dep j → bg j (star u)=star (bg j u)) :
    L.FrozenAt bg i (star ∘ F ∘ star) S.reflect N r C z := by
  let w := lowerPoint i z
  have he : lowerPoint i (star z) = star w := lowerPoint_star i z
  obtain ⟨hr,ht,ha,hv,hg,hd⟩ := h
  rw [he] at hr ht ha hv hg hd
  refine ⟨?_,?_,Complexify.analytic_star ha,congrArg star hv,?_,?_⟩
  · filter_upwards [(continuous_star.tendsto w).eventually hr,(continuous_snd.tendsto w).eventually hs] with u hu hs v hv he
    have hh := congrArg Prod.snd he
    change v.2 = u.2 at hh
    rw [← hh] at hs
    exact congrArg star (hu (star v) (hv.reflect hs) (by rw [lowerPoint_star,he]))
  · let A : Point n (ι→ℂ) ≃ₗᵢ[ℝ] Point n (ι→ℂ) := starₗᵢ ℝ
    let B : ℂ ≃ₗᵢ[ℝ] ℂ := starₗᵢ ℝ
    exact B.contDiff.contDiffAt.comp w (ht.comp w A.contDiff.contDiffAt)
  · rw [RowFormula.reflect,jetSize_star]
    exact hg
  have hx : S.reflect.live - S.reflect.frozen z = star ∘ (S.live-S.frozen (star z)) ∘ star := by
    funext x;exact (star_sub _ _).symm
  rw [hx,jetSize_star]
  exact hd.unstar

end Hilbert16.Flags.Layout
