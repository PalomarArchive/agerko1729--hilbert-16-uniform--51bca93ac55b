module

public import Hilbert16.Realization.Moving.Targets
public import Hilbert16.Realization.Moving.Prepare

@[expose] public section

/-! Ordinary targets in the free-input chart. Take driving tests
constant in the holomorphic variable and a backstep determined by
the finite budgets. The triangular coordinates realize the original
scales at the central point of each test. -/

noncomputable section

namespace Hilbert16.Elimination.Flagged

open Flags Layout Set Filter Topology

variable {ι : Type} [Fintype ι] {a : ℕ → ι → ℝ} (C : Flagged a) {M A B U p : ℝ}

def sample (y : C.box.Y) := (atTop : Filter ℕ) ×ˢ 𝓝 y

instance (y : C.box.Y) : (C.sample y).NeBot := by unfold sample; infer_instance

def before (y : C.box.Y) (B : ℝ) : C.layout.Ray (C.sample y) :=
  { C.ray y with
    height := fun _ => 1-B
    far := .inl (tendsto_map.comp tendsto_fst)
    backstep := B
    lower := Eventually.of_forall fun _ => by linarith
    real := fun _ _ _ => rfl
    bounded := C.bg_bounded y }

lemma ordinary_holo (y : C.box.Y) (B : ℝ) :
    ∃ Y, ∀ᶠ x in C.sample y, C.layout.Holo (B+1) Y ((C.before y B).test x) := by
  have h (i : Fin (C.n+1)) : ∃ K : ℝ, ∀ᶠ x in C.sample y, C.layout.dep i → ‖C.bg i x‖ ≤ K := by
    by_cases hi : C.layout.dep i
    · obtain ⟨K,hK⟩ := (C.bg_bounded y _ hi).bound
      exact ⟨K,hK.mono fun x h _ => by simpa using h⟩
    · exact ⟨0,Eventually.of_forall fun _ h => (hi h).elim⟩
  choose K hK using h
  obtain ⟨Y,hY⟩ := (finite_range K).bddAbove
  refine ⟨max Y 0,?_⟩
  filter_upwards [eventually_all.mpr hK] with x h
  change C.layout.Holo (B+1) (max Y 0) (fun i _ => (C.bg i x:ℂ))
  refine ⟨fun _ _ _ _ => analyticAt_const,by simp,fun _ _ i hi => ?_,by simp⟩
  rw [Complex.norm_real]
  exact (h i hi).trans ((hY (mem_range_self i)).trans (le_max_left _ _))

/-- A central point, with its original scale values, lies beyond
the prescribed number of stages. -/
theorem ordinary_tests (H : C.layout.Fixed M) (hA : M ≤ A) (hp : p ∈ Icc 2 U) (y : C.box.Y)
    (d : ℕ) (hB : 10*d+1 ≤ B) :
    ∃ T : C.layout.Moving (C.sample y) A B U p, T.M = M ∧ (∀ x, T.stage d x ≤ 0) ∧
      (∀ᶠ x in C.sample y, T.a x = (C.ray y).anchor x ∧ T.b x = (C.ray y).test x) ∧
      ∀ᶠ x in C.sample y, ∀ i, (T.D x).scale i 0 = C.weights.Z i.rev (C.input x) := by
  obtain ⟨Y,hY⟩ := C.ordinary_holo y B
  obtain ⟨T,hM,hd,hT⟩ := H.moving hA hp (C.before y B)
    (fun _ => show -B < 1-B by linarith) (tendsto_map.comp tendsto_fst) hY
  refine ⟨T,hM,?_,hT,?_⟩
  · intro x
    rw [Moving.stage,hd]
    change 1 - B + 10*d ≤ 0
    linarith
  filter_upwards [hT,eventually_all.mpr (C.ray_scales y)] with x hx h i
  change Real.exp (C.layout.realPath (T.a x) (T.b x) i 0) = C.scales i.rev.rev (C.input x)
  rw [hx.1,hx.2,Fin.rev_rev]
  exact h i

/-- Only raw band expansion and coefficient data remain to be
supplied, separately at each ordinary target. -/
def HasLeaf (g : C.box.Scalar) (v : Exponent (C.n+1)) (y : C.box.Y) (c : ℝ) (c' : ℂ) :=
  ∃ (M A U p : ℝ) (d : ℕ), C.layout.Fixed M ∧ M ≤ A ∧ p ∈ Icc 2 U ∧
    ∀ T : C.layout.Moving (C.sample y) A (10*d+1) U p, T.M = M →
      (∀ᶠ x in C.sample y, T.a x = (C.ray y).anchor x ∧ T.b x = (C.ray y).test x) →
      ∃ (Y : Type) (_ : Zero Y) (R : ℕ × C.box.Y → TestPath.Bands Y),
        T.Expands R ∧ (∀ᶠ x in C.sample y, (R x).admissible [] ∧ (R x).band [] 0 = g (C.input x)) ∧
        T.Regular (Fin.last C.n) 0 (T.zone (Fin.last C.n)) (Moving.raw R []) ∧
        T.Leaf R (Moving.coefficients v) c c' (Fin.last C.n) [] d

variable {C} {g : C.box.Scalar} {v : Exponent (C.n+1)} {y : C.box.Y} {c : ℝ} {c' : ℂ}

theorem HasLeaf.target (h : C.HasLeaf g v y c c') :
    (c:ℂ) = c' ∧ Tendsto (C.weights.normalize v g) (C.box.free ×ˢ 𝓝 y) (𝓝 c) := by
  obtain ⟨M,A,U,p,d,H,hA,hp,h⟩ := h
  obtain ⟨T,hM,hd,hT,hs⟩ := C.ordinary_tests H hA hp y d le_rfl
  obtain ⟨Y,hY,R,hR,hg,hr,hL⟩ := h T hM hT
  let _ := hY
  exact hL.target hR (hg.mono fun _ h => h.1) hr (fun _ => 0) (Eventually.of_forall hd)
    (C.input_filter y).le hs (hg.mono fun _ h => h.2)

theorem leading_of_leaf {f : C.box.Y → ℝ} {f' : C.box.Y → ℂ} (hf : AnalyticAt ℝ f C.box.b)
    (hn : ¬ f =ᶠ[𝓝 C.box.b] 0) (h : ∀ᶠ y in 𝓝 C.box.b, C.HasLeaf g v y (f y) (f' y)) :
    (fun y => (f y:ℂ)) =ᶠ[𝓝 C.box.b] f' ∧ Nonempty (C.box.Leading g) :=
  ⟨h.mono (fun _ hy => hy.target.1),⟨C.weights.leading v g f hf hn (h.mono fun _ hy => hy.target.2)⟩⟩

end Hilbert16.Elimination.Flagged
