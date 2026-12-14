module

public import Hilbert16.Flags.ResponseDerivative

@[expose] public section

/-! Differentiate a finite transition by taking a longer
truncation, interpolating on a short step and then removing
the extra terms. The original support is unchanged. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Spectrum TrialSegment Implicit
variable {W V ι : Type}

open Transfer
namespace QuotientEstimate
variable {ι : Type} {l : Filter ι} {Z : ι → ℂ} (hz : Tendsto (Complex.re ∘ Z) l atTop)
  (S : Support) (F : ι → ℝ → ℂ) (G : ℝ → ι → ℝ → ℂ)
local notation "𝒰" => (Complex.re ∘ Z)

def tail (t : ℝ) := F - ∑ u ∈ S.cut t, G u
def first (f : ι → ℝ → ℂ) (i : ι) := df f i 0

theorem tail_first (t : ℝ) (i : ι) (h : DifferentiableAt ℝ (F i) 0)
    (hg : ∀ u ∈ S.cut t, DifferentiableAt ℝ (G u i) 0) :
    first (tail S F G t) i = (first F - ∑ u ∈ S.cut t,first (G u)) i := by
  have he := (h.hasDerivAt.sub (HasDerivAt.sum (u := S.cut t) (fun u hu => (hg u hu).hasDerivAt))).deriv
  simpa only [first,df,tail,Pi.sub_apply,Finset.sum_apply] using he

variable {S F G}
include hz

theorem shorten {H : ι → ℂ} {P : ℝ → ι → ℂ} {a b : ℝ} (hab : a ≤ b)
    (h : Rate l 𝒰 a (H - ∑ t ∈ S.cut b,P t)) (hp : ∀ t ∈ S.set,Rate l 𝒰 t (P t)) :
    Rate l 𝒰 a (H - ∑ t ∈ S.cut a,P t) := by
  have hs : S.cut a ⊆ S.cut b := fun _ ht =>
    Support.mem_cut.mpr ⟨(Support.mem_cut.mp ht).1,(Support.mem_cut.mp ht).2.trans hab⟩
  have hh : (valueGrade hz).holds a (∑ t ∈ S.cut b \ S.cut a,P t) := by
    refine (valueGrade hz).sum fun t ht => ?_
    obtain ⟨hm,he⟩ := Finset.mem_sdiff.mp ht
    have hg := (Support.mem_cut.mp hm).1
    exact (hp t hg).weaken (le_of_not_ge fun h => he (Support.mem_cut.mpr ⟨hg,h⟩))
  have ha := (valueGrade hz).add h hh
  rw [← Finset.sum_sdiff hs] at ha
  simp only [sub_add_eq_sub_sub_swap,sub_add_cancel] at ha
  exact ha

theorem transitions (hf : ∀ᶠ i in l,DifferentiableAt ℝ (F i) 0)
    (hg : ∀ t ∈ S.set,∀ᶠ i in l,DifferentiableAt ℝ (G t i) 0)
    (hp : ∀ t ∈ S.set,Rate l 𝒰 t (first (G t)))
    (he : ∀ c,∃ t ≥ c,∃ a b,c ≤ a+b ∧
      (∀ᶠ q in zone l,ContDiffAt ℝ 2 (tail S F G t q.1) (q.2 * step 𝒰 a q.1)) ∧
      StripRate l 𝒰 (a+c) (stretch (tail S F G t) 𝒰 a) ∧
      StripRate l 𝒰 b (stretch (df (df (tail S F G t))) 𝒰 a)) :
    Support.Transitions l 𝒰 (first F) S (fun t => first (G t)) := by
  intro r
  obtain ⟨c,hc,hgap⟩ := S.right_gap r
  obtain ⟨t,ht,a,b,hb,h₂,h₀,h₃⟩ := he c
  have hs := interpolate hz h₂ h₀ h₃ hb
  have hv : (fun i => df (tail S F G t) i 0) =ᶠ[l] first F - ∑ u ∈ S.cut t,first (G u) := by
    filter_upwards [hf,(eventually_all_finset (S.cut t)).mpr (fun u hu => hg u (Support.mem_cut.mp hu).1)]
      with i hi hj
    exact tail_first S F G t i hi hj
  have hk := shorten hz ht (hs.congr hv) hp
  rw [hgap] at hk
  exact ⟨0,by simpa only [zero_sub,neg_mul] using hk r hc⟩
end QuotientEstimate

end Hilbert16.Flags.Response
