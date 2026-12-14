module

public import Hilbert16.Flags.ResponseEnds
public import Hilbert16.Flags.Segment.Orders

@[expose] public section

/-! The original rate of a weighted row is retained by its
trial derivatives. -/

noncomputable section
open Set Function Filter Topology
namespace Hilbert16.Flags.Response
open Layout Transfer Implicit
variable {α ι : Type} [Fintype ι] {m : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f m n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {i j : Fin (n+1)}
  {P : Probe (Point n (ι→ℂ))} {F : Point n (ι→ℂ) → ℂ} {H : RowFormula n (ι→ℂ)}
  {c : P.I → ℂ} {C b : ℝ} {N : ℕ}
local notation "U" => (Complex.re ∘ P.z)

theorem Sampling.piece {t : ℝ} (hs : Sampling L bg i P) (hz : P.z =ᶠ[P.l] coord i ∘ P.point)
    (hr : Orders P.l U 0 N P.anchor (fun x => F ∘ P.sample x)) :
    Orders P.l U t N P.anchor (fun x => (Expansion.weight (coord i) (-t)*F) ∘ P.sample x) := by
  let A := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (n+1) => ℂ) i).comp
    (ContinuousLinearMap.fst ℝ (Fin (n+1) → ℂ) (ι→ℂ))
  have hu : Orders P.l U 0 N P.anchor (fun x => coord i ∘ P.sample x) := by
    refine ((hs.levels N).linear P.large A).congr (.of_forall fun x => .of_forall fun w => ?_)
    change (lowerPoint i (P.sample x w)).1 i = _
    simp [lowerPoint,coord]
  have hv := hu.scale (Rate.const P.large ((-t:ℝ):ℂ))
  have hh : Rate P.l U t (fun x => Complex.exp (((-t:ℝ):ℂ)*coord i (P.point x))) := by
    intro c hc
    filter_upwards [hz,P.large.eventually_ge_atTop 0] with x hx ht
    change P.z x = coord i (P.point x) at hx
    rw [← hx,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right (neg_le_neg hc.le) ht
  have he := (hv.exponential P.large hh).mul P.large hr
  rw [add_zero] at he
  exact he

end Hilbert16.Flags.Response
