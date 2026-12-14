module

public import Hilbert16.Expansion.Tree
public import Hilbert16.Maximum.Hyperbolic

@[expose] public section

/-!
# Passing from real decay to collar estimates (§§6.15–6.16)

The inputs are inequalities on the coordinates, costs and domains.
The threshold of the real decay can vary with the target and is
absent from the conclusion.
-/

noncomputable section
open Set Filter Topology
namespace Hilbert16.Expansion.Level
open Maximum

variable (L : Level)

/-- Data at a central or bounded-slope target. The domain and the
weight H can both depend on the target. -/
structure Direct (z : ℂ) (d B : ℝ) where
  S : Setting
  H : ℝ
  pos : 0 < H
  hit : z ∈ S.Ω
  value : S.G z = L.G z
  ray : ∀ᶠ u : ℝ in atTop, S.G u = L.G u ∧ (S.L u).re ≤ L.scale u + 1
  inside : 0 ≤ (S.L z).re
  left : ∀ w ∈ frontier S.Ω, (S.L w).re ≤ (S.L z).re/4
  cost : ∀ i w, w ∈ S.Ω → w ∈ S.support i → (S.L z).re/4 ≤ (S.L w).re →
    H * (S.L w).re ≤ S.cost i w
  absorbs : S.Cg * (S.Z z).re ≤ H * (S.L z).re/4
  rate : d ≤ H * (S.L z).re/2
  uniform : S.prefactor correctionConstant S.Cg ≤ Real.exp B

theorem Direct.bound {L : Level} {z : ℂ} {d B : ℝ} (A : Direct L z d B) (hf : L.Flat) :
    ‖L.G z‖ ≤ Real.exp (B-d) := by
  have hflat : FlatRay A.S.G L.scale := by
    intro N hN
    obtain ⟨C,hC⟩ := hf N hN
    refine ⟨C,?_⟩
    filter_upwards [A.ray,hC] with u hu hc
    rwa [hu.1]
  have hr := A.S.rayBound_of_flat hflat (A.ray.mono fun _ h => h.2) A.S.Cg_nonneg A.pos
  have h := A.S.target_estimate correction correctionConstant_nonneg le_rfl A.pos hr
    A.hit A.inside A.left A.cost A.absorbs
  rw [A.value] at h
  rw [sub_eq_add_neg,Real.exp_add]
  exact h.trans (mul_le_mul A.uniform (Real.exp_le_exp.mpr (neg_le_neg A.rate))
    (Real.exp_pos _).le (Real.exp_pos _).le)

/-- Data for the large-slope tube. All its boundary targets use
the direct estimate, with individually chosen weights and left ends. -/
structure Tube (z : ℂ) (d B : ℝ) where
  Q : Set ℂ
  bounded : Bornology.IsBounded Q
  isOpen : IsOpen Q
  hit : z ∈ closure Q
  b : ℝ
  w : ℝ
  width : 0 ≤ w
  strip : ∀ y ∈ Q, b < y.re ∧ |y.im| < w/2
  regular : ContDiffOn ℝ 1 L.G Q
  cont : ContinuousOn L.G (closure Q)
  ψ : ℂ → ℂ
  hol : DiffContOnCl ℂ ψ Q
  t : ℝ
  M : ℝ
  nonneg : 0 ≤ M
  envelope : ∀ y ∈ Q, Real.exp (sinhWeight t ψ y).re * ‖CauchyGreen.dbar L.G y‖ ≤
    M * Real.exp (-y.re)
  C : ℝ
  boundary : ∀ y ∈ frontier Q, Nonempty (L.Direct y (sinhWeight t ψ y).re C)
  rate : d ≤ (sinhWeight t ψ z).re
  uniform : Real.exp C + 2 * (correctionConstant * M * Real.exp (-b) * (1+w)) ≤ Real.exp B

theorem Tube.bound {L : Level} {z : ℂ} {d B : ℝ} (A : Tube L z d B) (hf : L.Flat) :
    ‖L.G z‖ ≤ Real.exp (B-d) := by
  have h (y : ℂ) (hy : y ∈ frontier A.Q) :
      ‖L.G y‖ ≤ Real.exp A.C * Real.exp (-(sinhWeight A.t A.ψ y).re) := by
    obtain ⟨D⟩ := A.boundary y hy
    rw [← Real.exp_add,← sub_eq_add_neg]
    exact D.bound hf
  have hh := bounded_corrected A.bounded A.isOpen A.width A.strip (hol_sinhWeight A.hol _)
    A.regular A.cont A.nonneg A.envelope h A.hit
  rw [sub_eq_add_neg,Real.exp_add]
  exact hh.trans (mul_le_mul A.uniform (Real.exp_le_exp.mpr (neg_le_neg A.rate))
    (Real.exp_pos _).le (Real.exp_pos _).le)

def Targets (K : Collars ℂ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ ε in 𝓝[>] 0, ∃ B : ℝ, ∀ᶠ z in K.points ε,
    Nonempty (L.Direct z (c * K.V z) B) ∨ Nonempty (L.Tube z (c * K.V z) B)

/-- Step 2 of Theorem 6.2. -/
theorem Targets.small {L : Level} {K : Collars ℂ} (h : L.Targets K) (hf : L.Flat) :
    K.small L.G := by
  obtain ⟨c,hc,h⟩ := h
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with ε hε
  obtain ⟨B,hB⟩ := hε
  refine ⟨B,?_⟩
  filter_upwards [hB] with z hz
  rcases hz with ⟨⟨A⟩⟩ | ⟨⟨A⟩⟩
  · exact A.bound hf
  · exact A.bound hf

end Hilbert16.Expansion.Level
