module

public import Hilbert16.Interior.Noetherian
public import Hilbert16.Datum

@[expose] public section

/-!
# Finite tests by analytic directional derivatives

A finite set of iterated derivatives generates the differential
ideal at each point. Finitely many choices work on a compactum,
even when the vector fields drop rank on its boundary.
-/

noncomputable section
open Set Function Filter
open scoped Topology
namespace Hilbert16.Probe
open Flags.AnalyticGerm

variable {E ι κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {x : E} {K : Set E}

def Combination [Fintype κ] (f : E → ℝ) (g : κ → E → ℝ) (x : E) :=
  ∃ c : κ → E → ℝ, (∀ i, AnalyticAt ℝ (c i) x) ∧
    ∀ᶠ z in 𝓝 x, f z = ∑ i, c i z * g i z

omit [FiniteDimensional ℝ E] in
theorem Combination.near [Fintype κ] {f : E → ℝ} {g : κ → E → ℝ} (h : Combination f g x) :
    ∀ᶠ y in 𝓝 x, Combination f g y := by
  obtain ⟨c,hc,he⟩ := h
  filter_upwards [eventually_all.mpr fun i => (hc i).eventually_analyticAt,
    eventually_eventually_nhds.mpr he] with y hy he
  exact ⟨c,hy,he⟩

omit [FiniteDimensional ℝ E] in
theorem of_span [Fintype κ] {f : E → ℝ} {g : κ → E → ℝ} (hf : AnalyticAt ℝ f x)
    (hg : ∀ i, AnalyticAt ℝ (g i) x)
    (h : of f hf ∈ Submodule.span (RealGerm x) (range fun i => of (g i) (hg i))) :
    Combination f g x := by
  obtain ⟨b,hb⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp h
  let w := fun i => (b i).rep * g i
  have hw (i) : AnalyticAt ℝ (w i) x := (b i).analytic.mul (hg i)
  have he : of (fun z => ∑ i, w i z) (Finset.univ.analyticAt_fun_sum fun i _ => hw i) = of f hf := by
    rw [of_sum Finset.univ hw,← hb]
    apply Finset.sum_congr rfl
    intro i _
    rw [show of _ (hw i) = of _ (b i).analytic * of _ (hg i) from rfl,of_rep]
    rfl
  exact ⟨fun i => (b i).rep,fun i => (b i).analytic,(of_eq _ _).mp he.symm⟩

theorem finite_generators {g : κ → E → ℝ} (hg : ∀ i, AnalyticAt ℝ (g i) x) (k : κ) :
    ∃ S : Finset κ, k ∈ S ∧ ∀ i, Combination (g i) (fun j : ↥S => g j.val) x := by
  classical
  have : IsNoetherianRing (RealGerm x) := real_noetherian x
  let b := fun i => of (g i) (hg i)
  obtain ⟨U,hu,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (range b)).mp
    (IsNoetherian.noetherian (Submodule.span (RealGerm x) (range b)))
  choose l hl using (show ∀ u : U, ∃ j, b j = u.val from fun u => hu u.property)
  let S := insert k (Finset.univ.image l)
  have hs : (U : Set (RealGerm x)) ⊆ range (fun j : ↥S => b j.val) := by
    intro y hy
    let u : U := ⟨y,hy⟩
    exact ⟨⟨l u,Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ u))⟩,hl u⟩
  refine ⟨S,Finset.mem_insert_self ..,fun i => of_span (hg i) (fun j : ↥S => hg j.val) ?_⟩
  apply Submodule.span_mono hs
  rw [← he]
  exact Submodule.subset_span (mem_range_self i)

def test (v : ι → E → E) (f : E → ℝ) : List ι → E → ℝ
  | [] => f
  | i::w => fun z => fderiv ℝ (test v f w) z (v i z)

variable {v : ι → E → E} {f : E → ℝ}

omit [FiniteDimensional ℝ E] in
theorem analytic (hv : ∀ i, AnalyticAt ℝ (v i) x) (hf : AnalyticAt ℝ f x) (w : List ι) :
    AnalyticAt ℝ (test v f w) x := by
  induction w with
  | nil => exact hf
  | cons i w ih => exact analytic_bilin (ContinuousLinearMap.id ℝ _) ih.fderiv (hv i)

def Closed (v : ι → E → E) (f : E → ℝ) (S : Finset (List ι)) (x : E) : Prop :=
  [] ∈ S ∧ ∀ (w : ↥S) (i : ι),
    Combination (test v f (i::w.val)) (fun j : ↥S => test v f j.val) x

theorem local_closed [Fintype ι] (hv : ∀ i, AnalyticAt ℝ (v i) x) (hf : AnalyticAt ℝ f x) :
    ∃ S : Finset (List ι), ∀ᶠ y in 𝓝 x, Closed v f S y := by
  obtain ⟨S,hs,he⟩ := finite_generators (analytic hv hf) []
  refine ⟨S,(Eventually.of_forall fun _ => hs).and ?_⟩
  exact eventually_all.mpr fun w : ↥S => eventually_all.mpr fun i => (he (i::w.val)).near

theorem finite_cover [Fintype ι] (hk : IsCompact K) (hv : ∀ i, AnalyticOnNhd ℝ (v i) K)
    (hf : AnalyticOnNhd ℝ f K) :
    ∃ S : Finset (List ι), ∀ x ∈ K, ∃ T ⊆ S, Closed v f T x := by
  classical
  choose s hs using (show ∀ x : K, ∃ S : Finset (List ι), ∀ᶠ y in 𝓝 x.val, Closed v f S y from
    fun x => local_closed (fun i => hv i _ x.property) (hf _ x.property))
  let U := fun x : K => interior {y | Closed v f (s x) y}
  have hu : K ⊆ ⋃ x, U x := fun x hx =>
    mem_iUnion_of_mem ⟨x,hx⟩ (mem_interior_iff_mem_nhds.mpr (hs ⟨x,hx⟩))
  obtain ⟨t,ht⟩ := hk.elim_finite_subcover U (fun _ => isOpen_interior) hu
  refine ⟨t.biUnion s,fun x hx => ?_⟩
  obtain ⟨u,hu,hx⟩ := mem_iUnion₂.mp (ht hx)
  exact ⟨s u,Finset.subset_biUnion_of_mem s hu,interior_subset (s := {y | Closed v f (s u) y}) hx⟩

end Hilbert16.Probe
