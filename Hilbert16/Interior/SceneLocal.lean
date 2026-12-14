module

public import Hilbert16.Interior.SceneClassification

@[expose] public section

/-!
# The filter of tested planar loci

Every eventual condition on this filter holds throughout
one presented locus whose complement is also presented.
Open base intervals and inequalities on algebraic
profiles thus give genuine finite planar tests.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Projection Dulac

variable {α E : Type} (U : Generic α)

structure Patch where
  test : Test α
  decides : Decision square test
  supports : Supports U test

namespace Patch
variable {U}
def set (T : Patch U) := {x : Point α | x.2 ∈ region T.test x.1}

theorem physical (T : Patch U) : T.set ∈ U.filter := U.inside.and T.supports

def whole (U : Generic α) : Patch U :=
  ⟨fun _ _ => True,Decision.parameter encoded (fun _ => True),.of_forall fun _ => trivial⟩

def inter (S T : Patch U) : Patch U := ⟨_,S.decides.and T.decides,S.supports.and T.supports⟩

def ribbon (I : Ribbon U) : Patch U :=
  ⟨_,(Known.ident encoded).fst.interval I.area I.open' I.connected,I.physical⟩

def restrict (T : Patch U) {q : Test α} (h : Decision (region T.test) q) (hs : Supports U q) : Patch U :=
  ⟨_,T.decides.nest h,T.supports.and hs⟩
end Patch

namespace Generic

def tested : Filter (Point α) where
  sets := {s | ∃ I : Patch U, I.set ⊆ s}
  univ_sets := ⟨Patch.whole U,subset_univ _⟩
  sets_of_superset := by rintro _ _ ⟨I,hi⟩ h; exact ⟨I,hi.trans h⟩
  inter_sets := by
    rintro _ _ ⟨I,hi⟩ ⟨J,hj⟩
    exact ⟨I.inter J,fun _ h => ⟨hi ⟨h.1,h.2.1⟩,hj ⟨h.1,h.2.2⟩⟩⟩

theorem tested_le : ↑U.filter ≤ U.tested := fun _ ⟨I,hi⟩ => mem_of_superset I.physical hi

theorem patch {p : Point α → Prop} (h : ∀ᶠ z in U.tested, p z) :
    ∃ I : Patch U, ∀ a x, x ∈ region I.test a → p (a,x) := by
  obtain ⟨I,hi⟩ := h
  exact ⟨I,fun _ _ hx => hi hx⟩

theorem from_base : Tendsto project U.tested U.base := by
  rintro _ ⟨I,hi⟩
  exact ⟨Patch.ribbon I,fun _ h => hi h.2⟩
end Generic

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

def Track (f : Point α → E) := ∃ T : Patch U, Known (region T.test) (fun a x => f (a,x))

variable {U}

theorem Trace.track [FiniteDimensional ℝ E] {f : Line α → E} (h : Trace U f) : Track U (f ∘ project) := by
  obtain ⟨I,hI⟩ := h
  let T := Patch.ribbon I
  exact ⟨T,(Known.ident T.decides.yes).fst.compose hI fun _ _ h => h.2⟩

theorem Coordinate.track (D : Coordinate U) : Track U D.sample := by
  obtain ⟨I,h,_⟩ := D.traces
  exact ⟨Patch.ribbon I,h⟩

namespace Track
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Point α → E} {g : Point α → F}

theorem pair [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (h : Track U f) (k : Track U g) : Track U (fun x => (f x,g x)) := by
  obtain ⟨S,hs⟩ := h
  obtain ⟨T,ht⟩ := k
  let J := S.inter T
  exact ⟨J,(hs.restrict J.decides.yes (fun _ _ h => ⟨h.1,h.2.1⟩)).pair
    (ht.restrict J.decides.yes (fun _ _ h => ⟨h.1,h.2.2⟩))⟩

theorem lift_lt {f g : Point α → ℝ} (h : Track U f) (k : Track U g)
    (he : ∀ᶠ x in U.filter, f x < g x) : ∀ᶠ x in U.tested, f x < g x := by
  obtain ⟨T,ht⟩ := h.pair k
  exact ⟨T.restrict (ht.fst.lt ht.snd) he,fun _ hx => hx.2.2⟩

theorem const [FiniteDimensional ℝ E] (U : Generic α) (a : E) : Track U (fun _ => a) :=
  ⟨Patch.whole U,Known.const (Patch.whole U).decides.yes _⟩

theorem lift_ne {f : Point α → ℝ} (h : Track U f) (he : ∀ᶠ x in U.filter, f x ≠ 0) :
    ∀ᶠ x in U.tested, f x ≠ 0 := by
  obtain ⟨T,ht⟩ := h
  exact ⟨T.restrict (ht.eq (Known.const T.decides.yes 0)).not he,fun _ hx => hx.2.2⟩

theorem lift {f : Point α → ℝ} {l : ℝ} (h : Track U f) (he : Tendsto f U.filter (𝓝 l)) :
    Tendsto f U.tested (𝓝 l) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun b hb => ?_⟩
  · exact (const U _).lift_lt h (he.eventually (Ioi_mem_nhds ha))
  exact h.lift_lt (const U _) (he.eventually (Iio_mem_nhds hb))

theorem lift_complex {f : Point α → ℂ} {l : ℂ} (h : Track U f) (he : Tendsto f U.filter (𝓝 l)) :
    Tendsto f U.tested (𝓝 l) := by
  obtain ⟨T,ht⟩ := h
  have hd : Track U (fun x => ‖f x-l‖) := ⟨T,(ht.sub (Known.const T.decides.yes l)).norm⟩
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  simp only [dist_eq_norm]
  exact hd.lift_lt (const U _) (by simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp he ε hε)

end Track
end Hilbert16.Interior.Scene
