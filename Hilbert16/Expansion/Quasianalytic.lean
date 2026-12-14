module

public import Hilbert16.Expansion.Targets
public import Hilbert16.Maximum.Inner

@[expose] public section

/-!
# Quasianalyticity along one test (§6.2)

A coefficient in this theorem can itself be a germ or a pair of
germs. One must supply transition and gluing data for every finite
budget on the test. These include the geometry and defect costs at
the targets. Flatness is a conclusion.
-/

noncomputable section
open Set Filter Topology
namespace Hilbert16.Expansion
open Maximum

/-- A node represents a passable prefix together with choices of
junctions and domains. The array is indexed relative to this node.
The depth is the number of remaining nonterminal transitions. -/
structure Chart (ι A : Type*) where
  level : ι → Level
  depth : ι → ℕ
  array : ι → List ℝ → A

namespace Chart
variable {ι A : Type*} [Zero A] (C : Chart ι A)

def ZeroAt (i : ι) : Prop := ∀ e, C.array i e = 0

/-- A terminal transition. The normalized function satisfies the
hypotheses for the junction estimate. Its boundary coefficient
vanishes on small collars when its germ is zero. -/
def Terminal (i : ι) (a : ℝ) : Prop :=
  C.depth i = 0 ∧
  (C.array i [a] = 0 → ∀ᶠ ε in 𝓝[>] 0,
    (fun _ => (0:ℂ)) =ᶠ[(C.level i).K.points ε] (C.level i).child a) ∧
  ∃ (F : ℂ → ℂ) (J : Inner F),
    (C.level i).Normalizes a F ∧ ∀ᶠ u : ℝ in atTop, (u:ℂ) ∈ J.Ω

/-- A glued function has different formulas on the real ray and
on sufficiently small collars beyond the junction. -/
def Next (i : ι) (a : ℝ) (j : ι) : Prop :=
  C.depth j < C.depth i ∧ (∀ e, C.array j e = C.array i (a :: e)) ∧
    (C.level i).Normalizes a (C.level j).G ∧
    (∀ᶠ ε in 𝓝[>] 0, (C.level j).G =ᶠ[(C.level i).K.points ε] (C.level i).child a) ∧
    (C.level j).Targets (C.level i).K

def Budget (i : ι) (a M : ℝ) (I : Finset ℝ) : Prop :=
  a ∈ I ∧ a < M ∧ (C.level i).K.transition (C.level i).band (C.level i).child I M ∧
  ∀ b ∈ I, b ≤ a → (C.level i).K.isolates (C.level i).band (C.level i).child b →
    C.Terminal i b ∨ ∃ j, C.Next i b j

/-- The chosen finite support may have an inserted zero coefficient. -/
def AllOrders : Prop :=
  ∀ i, C.ZeroAt i → ∀ N : ℝ, 0 < N → ∃ a M I, N ≤ a ∧ C.Budget i a M I

theorem tree (h : C.AllOrders) :
    Level.ZeroTree (fun i : {i // C.ZeroAt i} => C.level i) (fun i => C.depth i) := by
  rintro ⟨i,hi⟩ N hN
  obtain ⟨a,M,I,ha,hI,hM,ht,hg⟩ := h i hi N hN
  refine ⟨a,M,I,ha,hI,hM,ht,?_⟩
  intro b hb hba he
  rcases hg b hb hba he with ⟨_,hc,F,J,hn,hr⟩ | ⟨j,hj,h₁,h₂,h₃,h₄⟩
  · left
    exact ⟨F,hn,⟨_,J.bounded_tail hr⟩,hc (hi [b])⟩
  · right
    have hz : C.ZeroAt j := fun e => (h₁ e).trans (hi _)
    exact ⟨⟨j,hz⟩,hj,h₂,h₃,h₄.small⟩

/-- Theorem 6.2(i) on a single test. -/
theorem flat (h : C.AllOrders) {i : ι} (hi : C.ZeroAt i) : (C.level i).Flat :=
  (C.tree h).flat ⟨i,hi⟩

/-- Earlier zero subtrees may precede a nonzero selected coefficient. -/
theorem isolate_first (h : C.AllOrders) {i : ι} {a M : ℝ} {I : Finset ℝ}
    (hB : C.Budget i a M I) (he : ∀ b ∈ I, b < a → ∀ e, C.array i (b :: e) = 0) :
    (C.level i).K.isolates (C.level i).band (C.level i).child a := by
  obtain ⟨hi,hm,ht,hg⟩ := hB
  refine Collars.isolate_ordered ht hi hm fun b hb hba hb' => ?_
  rcases hg b hb hba.le hb' with ⟨_,hc,_⟩ | ⟨j,_,h₁,_,h₃,h₄⟩
  · exact Collars.small_congr (C.level i).K.small_zero (hc (he b hb hba []))
  · have hz : C.ZeroAt j := fun e => (h₁ e).trans (he b hb hba e)
    exact Collars.small_congr (h₄.small (C.flat h hz)) h₃

/-- Theorem 6.2(iii) with an explicit root domain and its proxy
coordinates. Only eventual agreement on the real ray is needed. -/
theorem root_zero (h : C.AllOrders) {i : ι} (hi : C.ZeroAt i) (S : Setting)
    (hg : DifferentiableOn ℂ S.G S.Ω) (hq : S.q = 0) (hp : IsPreconnected S.Ω)
    (hr : ∀ᶠ u : ℝ in atTop, S.G u = (C.level i).G u ∧ (S.L u).re ≤ (C.level i).scale u + 1)
    {a : ℝ} (ha : 0 ≤ a) (hb : ∀ w ∈ frontier S.Ω, (S.L w).re ≤ a)
    (ht : ∃ z ∈ S.Ω, a < (S.L z).re) : EqOn S.G (fun _ => 0) S.Ω := by
  have hf : FlatRay S.G (C.level i).scale := by
    intro N hN
    obtain ⟨B,hB⟩ := C.flat h hi N hN
    refine ⟨B,?_⟩
    filter_upwards [hr,hB] with u hu hv
    rwa [hu.1]
  exact S.root_zero hg hq hp hf (hr.mono fun _ h => h.2) ha hb ht

end Chart
end Hilbert16.Expansion
