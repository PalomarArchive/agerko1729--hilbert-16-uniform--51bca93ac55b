module

public import Hilbert16.Interior.LinkShear
public import Hilbert16.Interior.LinkDualEquation
public import Hilbert16.Transfer.Residue.Model

@[expose] public section

/-! # Rational affine rates with positive speed on the active letters at zero -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Interior.Links.Dual
open Transfer Transfer.Cluster
variable {I : Type} (P : Profile I) (A : ℝ)

structure Origin : Prop where
  damp : Discrete P.damp
  speed : ∀ i, Discrete (P.ω i)
  fast : ∀ i ∈ P.live, 4*A ≤ (P.ω i).1

variable {P A}

theorem Origin.margin (h : Origin P A) : Margin P 0 (2*A) := by
  refine ⟨by simpa [rate] using h.damp.pos,fun i => by simpa [rate] using (h.speed i).pos,?_⟩
  intro i hi
  simp only [rate,mul_zero,add_zero]
  linarith [h.fast i hi]

theorem Origin.near [Finite I] (h : Origin P A) (hA : 0 < A) :
    ∀ᶠ s in 𝓝 (0:ℝ), 0 ≤ s → Margin P s A := by
  have hc (a : Charge) : Continuous (rate a) := continuous_const.add (continuous_const.mul continuous_id)
  have ht {a : Charge} (ha : Discrete a) : ∀ᶠ s in 𝓝 (0:ℝ), 0 ≤ s → 0 ≤ rate a s := by
    rcases ha.pos.eq_or_lt with hz|hp
    · exact .of_forall fun s hs => add_nonneg ha.pos (mul_nonneg (ha.tail hz.symm) hs)
    have hv : 0 < rate a 0 := by simpa [rate] using hp
    exact ((hc a).continuousAt.tendsto.eventually_const_lt hv).mono fun _ ht _ => ht.le
  have hf : ∀ᶠ s in 𝓝 (0:ℝ), ∀ i ∈ P.live, 2*A < rate (P.ω i) s := by
    refine (Set.toFinite _).eventually_all.mpr fun i hi => (hc _).continuousAt.tendsto.eventually_const_lt ?_
    simp only [rate,mul_zero,add_zero]
    linarith [h.fast i hi]
  filter_upwards [ht h.damp,eventually_all.mpr fun i => ht (h.speed i),hf] with s hd hs hf hv
  exact ⟨hd hv,fun i => hs i hv,fun i hi => (hf i hi).le⟩

variable {Q Y : Type} [Fintype I] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    {D : RealForm Q Y} {R : RealKey Q I → ℝ} {p : Q} (T : Taylor D R p) (hA : 0 < A)

theorem small (h : Origin P A) : ∃ B, (input T P hA 0).family.Small B := by
  obtain ⟨S,hS⟩ := lattice h.damp h.speed
  refine ⟨S,(input T P hA 0).small hS ?_⟩
  have hh := fast P h.margin 0
  rw [sub_self,Complex.ofReal_zero] at hh
  exact hh

end Hilbert16.Interior.Links.Dual

