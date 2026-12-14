module

public import Hilbert16.Expansion.Isolation
public import Hilbert16.Maximum.Flat

@[expose] public section

/-!
# Real decay for formally zero prefixes (§6.6)

The hypotheses describe a class of admissible gluings for a single
test. The index can record all previous choices of junctions, prefixes
and budgets. No uniform bound on the number of children is needed.
The level decreases strictly while the exponent increases strictly
within each finite budget.
-/

noncomputable section
open Set Filter Topology
namespace Hilbert16.Expansion

theorem Collars.small_congr {X : Type*} {K : Collars X} {f g : X → ℂ}
    (hf : K.small f) (he : ∀ᶠ ε in 𝓝[>] 0, f =ᶠ[K.points ε] g) : K.small g := by
  obtain ⟨c,hc,hf⟩ := hf
  refine ⟨c,hc,?_⟩
  filter_upwards [hf,he] with ε h₁ h₂
  obtain ⟨B,h₁⟩ := h₁
  refine ⟨B,?_⟩
  filter_upwards [h₁,h₂] with z hz he
  rwa [← he]

theorem Collars.small_zero {X : Type*} (K : Collars X) : K.small (fun _ => 0) :=
  ⟨1,one_pos,Eventually.of_forall fun _ => ⟨0,Eventually.of_forall
    fun _ => by simp [Real.exp_nonneg]⟩⟩

/-- Isolate a selected coefficient. Only *earlier* children must
be small. The selected child may represent a leading term. -/
theorem Collars.isolate_ordered {X : Type*} {K : Collars X} {S : X → ℂ}
    {T : ℝ → X → ℂ} {I : Finset ℝ} {a M : ℝ} (h : K.transition S T I M)
    (ha : a ∈ I) (hM : a < M)
    (step : ∀ b ∈ I, b < a → K.isolates S T b → K.small (T b)) :
    K.isolates S T a := by
  let J := (I : Set ℝ) ∩ Iic a
  have ht : J.WellFoundedOn (· < ·) := (I.finite_toSet.subset inter_subset_left).wellFoundedOn
  refine ht.induction (P := K.isolates S T) ⟨ha,le_refl a⟩ ?_
  intro b hb ih
  apply Collars.isolate h hb.1 (lt_of_le_of_lt hb.2 hM)
  intro d hd hdb
  have hda := lt_of_lt_of_le hdb hb.2
  exact step d hd hda (ih d ⟨hd,hda.le⟩ hdb)

/-- Data on the real ray and on fixed small collars for one glued prefix. -/
structure Level where
  G : ℂ → ℂ
  scale : ℝ → ℝ
  nonneg : ∀ᶠ u : ℝ in atTop, 0 ≤ scale u
  K : Collars ℂ
  band : ℂ → ℂ
  child : ℝ → ℂ → ℂ

namespace Level

def Flat (L : Level) : Prop := Maximum.FlatRay L.G L.scale

def Normalizes (L : Level) (b : ℝ) (g : ℂ → ℂ) : Prop :=
  ∀ᶠ u : ℝ in atTop, g u = Real.exp (b * L.scale u) * L.G u

def BoundedRay (g : ℂ → ℂ) : Prop :=
  ∃ B : ℝ, ∀ᶠ u : ℝ in atTop, ‖g u‖ ≤ Real.exp B

theorem Flat.bounded {L : Level} (h : L.Flat) : BoundedRay L.G := by
  obtain ⟨B,hB⟩ := h 1 one_pos
  refine ⟨B,?_⟩
  filter_upwards [hB,L.nonneg] with u h₁ h₂
  exact h₁.trans (Real.exp_le_exp.mpr (by linarith))

theorem Normalizes.decay {L : Level} {g : ℂ → ℂ} {b : ℝ} (h : L.Normalizes b g)
    (hg : BoundedRay g) : Estimate atTop L.scale (fun u : ℝ => L.G u) b := by
  obtain ⟨B,hB⟩ := hg
  refine ⟨B,?_⟩
  filter_upwards [h,hB] with u he hu
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),mul_comm] at hu
  rw [Real.exp_sub]
  exact (le_div_iff₀ (Real.exp_pos _)).mpr hu

/-- The terminal alternative corresponds to a vanishing coefficient germ.
In the other alternative the next level agrees with the child on smaller
collars, and the weighted estimate there applies once real decay is known. -/
def Step {ι : Type*} (L : ι → Level) (depth : ι → ℕ) (i : ι) (b : ℝ) : Prop :=
  (∃ g, (L i).Normalizes b g ∧ BoundedRay g ∧
    (∀ᶠ ε in 𝓝[>] 0, (fun _ => (0:ℂ)) =ᶠ[(L i).K.points ε] (L i).child b)) ∨
  ∃ j, depth j < depth i ∧ (L i).Normalizes b (L j).G ∧
    (∀ᶠ ε in 𝓝[>] 0, (L j).G =ᶠ[(L i).K.points ε] (L i).child b) ∧
    ((L j).Flat → (L i).K.small (L j).G)

/-- The indices here stand for passable *formally zero* prefixes only.
The finite budget may insert a zero coefficient past any specified order. -/
def ZeroTree {ι : Type*} (L : ι → Level) (depth : ι → ℕ) : Prop :=
  ∀ (i : ι) (N : ℝ), 0 < N → ∃ (a M : ℝ) (I : Finset ℝ), N ≤ a ∧ a ∈ I ∧ a < M ∧
    (L i).K.transition (L i).band (L i).child I M ∧
    ∀ b ∈ I, b ≤ a → (L i).K.isolates (L i).band (L i).child b → Step L depth i b

/-- Steps 1 and 3 of Theorem 6.2. Boundedness of a normalized child
on the ray follows from the induction hypothesis at that child. -/
theorem ZeroTree.flat {ι : Type*} {L : ι → Level} {d : ι → ℕ}
    (h : ZeroTree L d) (i : ι) : (L i).Flat := by
  induction n : d i using Nat.strong_induction_on generalizing i with
  | h k ih =>
    intro N hN
    obtain ⟨a,M,I,ha,hi,hm,ht,hs⟩ := h i N hN
    have isolate (b) (hb : b ∈ I) (hb' : b ≤ a)
        (he : (L i).K.isolates (L i).band (L i).child b) :
        (L i).K.small ((L i).child b) ∧ Estimate atTop (L i).scale (fun u : ℝ => (L i).G u) b := by
      rcases hs b hb hb' he with ⟨g,hg,hbd,hzero⟩ | ⟨j,hj,hg,heq,hsmall⟩
      · exact ⟨Collars.small_congr (L i).K.small_zero hzero,hg.decay hbd⟩
      · have hf := ih (d j) (n ▸ hj) j rfl
        exact ⟨Collars.small_congr (hsmall hf) heq,hg.decay hf.bounded⟩
    have h₁ := Collars.isolate_ordered ht hi hm (fun b hb hl he => (isolate b hb hl.le he).1)
    exact (isolate a hi le_rfl h₁).2.weaken (L i).nonneg ha

end Level
end Hilbert16.Expansion
