module

public import Hilbert16.Flags.Segment.Capture

@[expose] public section

/-! A fixed buffer on each master suffices to test any
one finite estimate near its side. -/

noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Response TrialSegment Implicit Gaussian Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {k : Filter γ}
  {f : Frame α} {n d : ℕ} {B A p C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β → Gaussian.Request ι d} {i j : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {P : L.TargetFamily m B (Y:=ι → ℂ)}

variable (P) (i : Fin (n+1))

def fence (p A : ℝ) :=
  m ⊓ 𝓟 {x | P.place x ∈ L.targetZone (P.anchor x) (P.background x) A B p i ∧
    ∀ j < i,0 ≤ height j (P.point x)} ⊓ comap (P.margin i) (𝓝 0)

omit [Fintype ι] in
lemma wall_antitone {x : β} (h : ∀ j < i,0 ≤ height j (P.point x)) (p : ℝ) :
    Antitone (fun A => (P.wall i p A x).re) := by
  intro u v huv
  simp only [wall_eq,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.re_sum]
  have he : 0 ≤ ∑ j ∈ Finset.Iio i,((P.point x).1 j).re :=
    Finset.sum_nonneg fun j hj => h j (Finset.mem_Iio.mp hj)
  exact sub_le_sub_right (sub_le_sub_left (mul_le_mul_of_nonneg_right huv he) _) _

omit [Fintype ι] in
theorem fences (p : ℝ) : (atTop : Filter ℝ).bind (P.fence i p) ≤ P.rim i p := by
  refine le_inf (le_inf ?_ (le_iInf fun A => ?_)) ?_
  · intro s hs
    exact eventually_bind.mpr (.of_forall fun u => (show P.fence i p u ≤ m from inf_le_left.trans inf_le_left) hs)
  · apply le_principal_iff.mpr
    apply eventually_bind.mpr
    filter_upwards [eventually_ge_atTop A] with u hu
    have he : ∀ᶠ x in P.fence i p u,P.place x ∈ L.targetZone (P.anchor x) (P.background x) u B p i ∧
        ∀ j < i,0 ≤ height j (P.point x) := le_principal_iff.mp (inf_le_left.trans inf_le_right)
    exact he.mono fun x hx => ⟨hx.1.1,hx.1.2.trans (P.wall_antitone i hx.2 p hu)⟩
  intro s hs
  exact eventually_bind.mpr (.of_forall fun u => (show P.fence i p u ≤ comap (P.margin i) (𝓝 0) from inf_le_right) hs)

end Hilbert16.Flags.Layout.TargetFamily
