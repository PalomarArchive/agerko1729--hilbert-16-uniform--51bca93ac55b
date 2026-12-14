module

public import Hilbert16.Interior.ClockScheme

@[expose] public section

/-! # Bounded prepared outputs as extra independent profile coordinates -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene.Scheme
open Base

variable {α ι : Type} [Fintype ι] {U : Generic α} {C : Clock U}
  {f : ι → ScalarAt α} (S : Scheme C f)

def full := S.vanishes ∧ ∀ i, (S.output i).weight ≠ 0 →
  ∀ l, Tendsto (C.value (S.output i)) U.line (𝓝 l) → l = 0

theorem complete (h : ∀ i, Controlled U (f i)) (old : α → ℝ) :
    ∃ C : Clock U, C.nearer old ∧ ∃ T : Scheme C f, T.full := by
  obtain ⟨C,hc,S,hs⟩ := prepare h old
  by_cases he : S.full
  · exact ⟨C,hc,S,he⟩
  have hn := not_and.mp he hs
  push Not at hn
  obtain ⟨j,hj,l,hp,hl⟩ := hn
  obtain ⟨b⟩ := C.bin hj hl hp
  obtain ⟨T,hT,ht⟩ := S.rebase b
  exact ⟨b.clock,(b.nearer.and hc).mono (fun _ h => h.1.trans h.2),T,ht,fun i h => (h (hT i)).elim⟩

def args (z : Line α) (j : S.J) := C.value (S.input j) z

theorem limit : Tendsto S.args U.line (𝓝 S.point) := tendsto_pi_nhds.mpr S.converges

theorem unit_limit (i : ι) : Tendsto (fun z => S.shape (S.args z) i) U.line (𝓝 (S.shape S.point i)) :=
  (analyticAt_pi_iff.mp S.analytic i).continuousAt.tendsto.comp S.limit

theorem output_limit {i : ι} {l : ℂ} (h : Tendsto (f i) U.line (𝓝 l)) :
    Tendsto (C.value (S.output i)) U.line (𝓝 (l/S.shape S.point i)) := by
  have hu := S.unit_limit i
  refine (h.div hu (S.margin i)).congr' ?_
  filter_upwards [S.formula.filter_mono U.line_le,hu.eventually_ne (S.margin i)] with z hz hn
  exact (div_eq_iff hn).mpr (hz i)

theorem weight_zero (hs : S.full) {i : ι} {l : ℂ} (hl : l ≠ 0) (h : Tendsto (f i) U.line (𝓝 l)) :
    (S.output i).weight = 0 := by
  by_contra he
  exact div_ne_zero hl (S.margin i) (hs.2 i he _ (S.output_limit h))

end Hilbert16.Interior.Scene.Scheme

