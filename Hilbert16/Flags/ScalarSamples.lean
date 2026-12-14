module

public import Hilbert16.Flags.SignedJump

@[expose] public section

/-! Allow flat endpoint errors in the Taylor tracks of the
two neighbouring implicit roots. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Spectrum
open Exponent TrialSegment
variable {R T : Type*} [CommRing R] [CommRing T] (S : Spectrum 1)

open Transfer
variable {n q : ℕ} {Y : Type} (F : Point n Y → ℂ)
  (C : ScalarArray (Point n Y → ℂ)) (H : Point n Y → ℂ) (E : ScalarArray (Point n Y → ℂ))
variable {S F C H E} {d₀ : Tree n Y q} {P : Tree n Y q → Prop}
    (D : S.OutputTree F C H E d₀ P)

variable {ι : Type} {l : Filter ι} {Z : ι → ℂ}
    (x y : ι → Point n Y) (hz : Tendsto (Complex.re ∘ Z) l atTop)
    {d K : ι → ℂ} {V W : Support} {v w : ℝ → ι → ℂ}


open Expansion Implicit
variable {x y hz}

theorem ScalarTrack.limit_one (j : ScalarTrack hz (pullAt y) 0 d v C) {J : ℂ}
    (hs : Tendsto (uncurry (j.values 1)) (zone l) (𝓝 J)) :
    Tendsto ((C 0 1) ∘ y) l (𝓝 J) := by
  have ht : Tendsto (TaylorTrack.coeff j.values 1) l (𝓝 J) :=
    (hs.comp (tendsto_section (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩))).congr'
      (.of_forall fun i => by simp [TaylorTrack.coeff])
  have hu : Rate l (Complex.re ∘ Z) 1 (TaylorTrack.coeff j.values 1 - (C 0 1) ∘ y) := by
    have hf := j.child 1 1
    rw [rate_zero] at hf
    exact hf
  simpa only [Pi.sub_apply,sub_sub_cancel,sub_zero] using ht.sub ((hu.decays one_pos).tendsto hz)

theorem BandRows.solve (h : S.BandRows hz (pullAt y) d K V v C)
    (hf : ∀ a, Rate l (Complex.re ∘ Z) a K)
    (hc : ∀ a, Rate l (Complex.re ∘ Z) a ((C 0 0) ∘ y))
    (j : ScalarTrack hz (pullAt y) 0 d v C) {J : ℂ} (hJ : J ≠ 0)
    (hs : Tendsto (uncurry (j.values 1)) (zone l) (𝓝 J)) :
    S.BandSolve hz (pullAt y) d K V v C (C 0 1)⁻¹ := by
  have ht := j.limit_one hs
  refine ⟨h, fun a => ⟨hf a,hc a⟩, fun _ => Rate.zero ?_,?_,j,J,hJ,hs⟩
  · filter_upwards [ht.eventually_ne hJ] with i hi
    exact sub_eq_zero.mpr (inv_mul_cancel₀ hi).symm
  exact Rate.bounded hz ((ht.inv₀ hJ).norm.eventually_le_const (lt_add_one ‖J⁻¹‖))

def arrayShift (a : ℝ) (B : ScalarArray R) : ScalarArray R := fun p => B (rate (p.head-a))

def ScalarTrack.shift (a p : ℝ) (j : ScalarTrack hz (pullAt y) (p-a) d w E) :
    ScalarTrack hz (pullAt y) p d (fun t => w (t-a)) (arrayShift a E) :=
  ⟨j.values,j.valid,j.child,j.parent⟩

end Hilbert16.Flags.Spectrum
