module

public import Hilbert16.Insertion.Product
public import Hilbert16.Elimination.Weights

@[expose] public section

/-!
# Independent analytic chart coordinates of a saturated layout

The anchor type need not be a vector space. Openness at
the anchor is used to certify identities of the entire
back-substituted expressions by analytic continuation.
-/

noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Insertion
open Flags
variable {α : Type} (f : Frame α) {l : Filter α}

abbrev X := ↥f.free → ℝ
abbrev Y := ↥f.ordinary → ℝ
abbrev Space := X f × Y f
def read (a : α) : Space f := (fun i => i.val a,fun i => i.val a)
def active := {a : α | ∀ x ∈ f.dependent, 0 < x a}
def Full (l : Filter α) : Prop := ∀ᶠ a in l, read f '' active f ∈ 𝓝 (read f a)

def Represents (z : α → ℝ) (u : Space f → ℝ) : Prop :=
  (∀ y, AnalyticAt ℝ u y) ∧ ∀ a ∈ active f, u (read f a) = z a

def functions : Submodule ℝ (α → ℝ) where
  carrier := {z | ∃ u, Represents f z u}
  zero_mem' := ⟨0,fun _ => analyticAt_const,fun _ _ => rfl⟩
  add_mem' := by
    rintro _ _ ⟨u,hu,he⟩ ⟨v,hv,hg⟩
    exact ⟨u+v,fun _ => (hu _).add (hv _),fun a ha => congrArg₂ (· + ·) (he a ha) (hg a ha)⟩
  smul_mem' := by
    rintro t _ ⟨u,hu,he⟩
    exact ⟨t • u,fun _ => (hu _).const_smul,fun a ha => congrArg (t • ·) (he a ha)⟩

def freeCoord (i : ↥f.free) : Space f →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst _ _ _)
def ordinary (i : ↥f.ordinary) : Space f →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd _ _ _)

variable {f} [l.NeBot]

theorem dim (hf : f.Valid l) : Module.finrank ℝ (Space f) = f.coords.card := by
  rw [hf.coords_card]
  simp [Space,X,Y,Module.finrank_prod]

omit [l.NeBot] in
theorem late (hf : f.Valid l) : ∀ᶠ a in l, a ∈ active f :=
  f.dependent.eventually_all.mpr fun z hz => (hf.scales.grows z (hf.dep hz)).eventually_gt_atTop 0

theorem representatives (hf : f.Valid l) :
    Submodule.span ℝ (↑f.nodes : Set (α → ℝ)) ≤ functions f := by
  refine hf.back_substitute _ ⟨1,fun _ => analyticAt_const,fun _ _ => rfl⟩ ?_ ?_
  · intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · exact ⟨freeCoord f ⟨z,h⟩,(freeCoord f _).analyticAt,fun _ _ => rfl⟩
    exact ⟨ordinary f ⟨z,h⟩,(ordinary f _).analyticAt,fun _ _ => rfl⟩
  · rintro z hz ⟨u,hu,he⟩
    exact ⟨Real.exp ∘ u,fun _ => (hu _).rexp,fun a ha =>
      (congrArg Real.exp (he a ha)).trans (Real.exp_log (ha z hz))⟩

theorem Full.unique {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : Full f l) {u v : Space f → E} (hu : ∀ y, AnalyticAt ℝ u y) (hv : ∀ y, AnalyticAt ℝ v y)
    (he : ∀ a ∈ active f, u (read f a) = v (read f a)) : u = v := by
  obtain ⟨a,ha⟩ := h.exists
  have hg : u =ᶠ[𝓝 (read f a)] v := by
    filter_upwards [ha] with z hz
    obtain ⟨b,hb,rfl⟩ := hz
    exact he b hb
  have ht : AnalyticOnNhd ℝ u univ := fun y _ => hu y
  exact funext fun y => ht.eqOn_of_preconnected_of_eventuallyEq (fun x _ => hv x)
    isPreconnected_univ (mem_univ _) hg (mem_univ y)

theorem initial {ι : Type} [Fintype ι] {a : ℕ → ι → ℝ} (C : Elimination.Flagged a) :
    Full C.frame (map (a ∘ C.σ) atTop) := by
  have h : read C.frame '' active C.frame = univ := eq_univ_of_forall fun q =>
    ⟨C.back q,C.back_mem q,C.coords_back q⟩
  exact Eventually.of_forall fun _ => by rw [h]; exact univ_mem

end Hilbert16.Insertion
