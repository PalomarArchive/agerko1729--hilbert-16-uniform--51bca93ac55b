module

public import Hilbert16.Flags.ScalarTrial
public import Hilbert16.Flags.SideAlgebra

@[expose] public section

/-! Rates on arbitrary sample filters and the real support
corresponding to a one-scale spectrum. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Spectrum
open Exponent TrialSegment
variable {R T : Type*} [CommRing R] [CommRing T] (S : Spectrum 1)

open Transfer
variable {ι : Type} {l : Filter ι} {Z : ι → ℂ} (hz : Tendsto (Complex.re ∘ Z) l atTop)

def valueGrade : Grade (ι → ℂ) where
  holds a t := Implicit.Rate l (Complex.re ∘ Z) a t
  weaken := Implicit.Rate.weaken
  zero _ := .zero (.of_forall fun _ => rfl)
  one := .const hz 1
  add h k := h.add k hz
  neg h := h.neg
  mul h k := h.product k (.of_forall fun _ => norm_mul_le _ _)

theorem frozen_value (p : Exponent 1) : (valueGrade hz).holds p.head (JetRate.character Z (.ofAdd p)) := by
  intro a ha
  filter_upwards [hz.eventually_ge_atTop 0] with i hi
  change ‖Complex.exp (-(p.head:ℂ) * Z i)‖ ≤ _
  rw [Complex.norm_exp,Real.exp_le_exp]
  simp only [Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,neg_zero,zero_mul,sub_zero]
  exact mul_le_mul_of_nonneg_right (neg_le_neg ha.le) hi

def realSupport : Support := ⟨head '' (S.M : Set (Exponent 1)),S.tree.1⟩
theorem mem_realSupport {p : ℝ} : p ∈ S.realSupport.set ↔ rate p ∈ S.M := by
  constructor
  · rintro ⟨t,ht,rfl⟩; rwa [rate_head]
  exact fun h => ⟨rate p,h,rfl⟩

theorem realSupport_nonneg : S.realSupport.set ⊆ Ici 0 :=
  fun _ h => le_of_not_gt fun ht => (S.nonneg (S.mem_realSupport.mp h)).not_gt (head_lt_head.mp ht)

def ofRealSupport (D : Support) (hd : D.set ⊆ Ici 0) : Spectrum 1 :=
  generate (rate '' D.set) ⟨D.finite.mono (by rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩; exact hp),fun _ => trivial⟩
    (by rintro _ ⟨p,hp,rfl⟩; exact le_of_not_gt fun h => (show 0 ≤ p from hd hp).not_gt (head_lt_head.mpr h))

theorem include_support (D : Support) (hd : D.set ⊆ Ici 0) : D.set ⊆ (ofRealSupport D hd).realSupport.set :=
  fun p hp => (mem_realSupport _).mpr (AddSubmonoid.subset_closure ⟨p,hp,rfl⟩)

def before (κ : ℝ) := (S.below κ).image head
@[simp] theorem mem_before {p κ} : p ∈ S.before κ ↔ p ∈ S.realSupport.set ∧ p < κ := by
  rw [before,Finset.mem_image]
  exact ⟨fun ⟨t,ht,he⟩ => he ▸ ⟨⟨_,(S.mem_below.mp ht).1,rfl⟩,(S.mem_below.mp ht).2⟩,
    fun ⟨hp,ht⟩ => ⟨rate p,S.mem_below.mpr ⟨S.mem_realSupport.mp hp,ht⟩,rfl⟩⟩

theorem sum_before (F : ℝ → T) (κ : ℝ) : ∑ t ∈ S.before κ,F t = ∑ p ∈ S.below κ,F p.head :=
  Finset.sum_image (fun _ _ _ _ hp => by simpa using congrArg rate hp)

end Hilbert16.Flags.Spectrum
