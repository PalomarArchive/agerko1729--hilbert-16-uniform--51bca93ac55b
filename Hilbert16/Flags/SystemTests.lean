module

public import Hilbert16.Flags.SystemSites
public import Hilbert16.Realization.Moving.Ordinary

@[expose] public section

/-! Neighboring tests with a prescribed finite number of stages. -/
noncomputable section
open Function Filter Asymptotics Set Topology
namespace Hilbert16.Insertion.System
open Flags Layout Elimination
variable {α : Type} (C : System α) {y : C.box.Y} {M A B U p : ℝ}

lemma ordinary_holo (y : C.box.Y) (B : ℝ) :
    ∃ Y, ∀ᶠ x in C.sample y, C.M.Holo (B+1) Y ((C.ray y).test x) := by
  have h (i : Fin (C.n+1)) : ∃ K : ℝ, ∀ᶠ x in C.sample y, C.M.dep i → ‖C.background i x‖ ≤ K := by
    by_cases hi : C.M.dep i
    · obtain ⟨K,hK⟩ := (C.bounded y _ hi).bound
      exact ⟨K,hK.mono fun x h _ => by simpa using h⟩
    · exact ⟨0,Eventually.of_forall fun _ h => (hi h).elim⟩
  choose K hK using h
  obtain ⟨Y,hY⟩ := (finite_range K).bddAbove
  refine ⟨max Y 0,?_⟩
  filter_upwards [eventually_all.mpr hK] with x h
  change C.M.Holo (B+1) (max Y 0) (fun i _ => (C.background i x:ℂ))
  refine ⟨fun _ _ _ _ => analyticAt_const,by simp,fun _ _ i hi => ?_,by simp⟩
  rw [Complex.norm_real]
  exact (h i hi).trans ((hY (mem_range_self i)).trans (le_max_left _ _))

variable {m : Ultrafilter C.Site}

def resetLayout (hm : (m : Filter C.Site) ≤ C.around y) :
    Layout C.f (map C.reset m) C.n :=
  letI := C.topology
  (C.reset_nearby hm).layout C.M (C.f.decided_ultra (m.map C.reset))

lemma reset_rule (hm : (m : Filter C.Site) ≤ C.around y) : (C.resetLayout hm).SameRule C.M :=
  ⟨rfl,rfl,rfl⟩

def resetRay (hm : (m : Filter C.Site) ≤ C.around y) : (C.resetLayout hm).Ray (m : Filter C.Site) :=
  (C.resetLayout hm).perturb tendsto_map (fun i => C.background i ∘ C.ordinaryAt)
    (fun i hi => (C.bounded y i hi).comp_tendsto ((C.ordinaryAround y).mono_left hm))

theorem reset_scales (hm : (m : Filter C.Site) ≤ C.around y) (j : Fin (C.n+1)) :
    (C.resetRay hm).Z j =ᶠ[(m : Filter C.Site)] C.node j ∘ Prod.snd := by
  let G := C.resetLayout hm
  let R := C.resetRay hm
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    by_cases hj : C.M.dep j
    · have he : ∀ᶠ x in (m : Filter C.Site), ∀ k, k < j → R.Z k x = C.node k x.2 := by
        refine eventually_all.mpr fun k => ?_
        by_cases hk : k < j
        · exact (ih k hk).mono fun _ h _ => h
        exact Eventually.of_forall fun _ h => (hk h).elim
      filter_upwards [he] with x hx
      have h := congrFun (R.eq_dep hj) x
      simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
      change R.F j x = (∑ k, C.M.coeff j k * R.Z k x) + C.background j (C.ordinaryAt x) at h
      change Real.exp (R.F j x) = C.node j x.2
      rw [h,C.dependent hj]
      congr 2
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : C.M.coeff j k = 0
      · simp [hk]
      rw [hx k ((C.M.coeff_le_child hk).trans_lt (C.M.child_lt hj))]
    have he : R.Z j =ᶠ[(m : Filter C.Site)] G.scale j ∘ C.reset :=
      G.perturb_free tendsto_map (fun i => C.background i ∘ C.ordinaryAt)
        (fun i hi => (C.bounded y _ hi).comp_tendsto ((C.ordinaryAround y).mono_left hm)) hj
    filter_upwards [he,(C.reset_spec y).filter_mono hm] with x hx hr
    change R.Z j x = C.M.scale j (C.reset x) at hx
    change R.Z j x = C.node j x.2
    rw [hx,C.free_node hj]
    exact congrFun (congrArg Prod.fst hr.2) (C.index hj)

def resetBefore (hm : (m : Filter C.Site) ≤ C.around y) (B : ℝ) : (C.resetLayout hm).Ray (m : Filter C.Site) :=
  { C.resetRay hm with
    height := fun _ => 1-B
    far := .inl tendsto_map
    backstep := B
    lower := Eventually.of_forall fun _ => by linarith
    real := fun _ _ _ => rfl
    bounded := (C.resetRay hm).bounded }

theorem near_tests (hm : (m : Filter C.Site) ≤ C.around y) (H : C.M.Fixed M) (hA : M ≤ A)
    (hp : p ∈ Icc 2 U) (d : ℕ) (hd' : 10*d+1 ≤ B) :
    ∃ T : C.M.Moving (m : Filter C.Site) A B U p, (∀ x, T.stage d x ≤ 0) ∧
      (∀ᶠ x in (m : Filter C.Site), T.b x = (C.ray y).test (C.ordinaryAt x)) ∧
      ∀ᶠ x in (m : Filter C.Site), ∀ i, (T.D x).scale i 0 = C.W.Z i.rev x.2 := by
  let h := C.reset_rule hm
  obtain ⟨Y,hY⟩ := C.ordinary_holo y B
  have hh : ∀ᶠ x in (m : Filter C.Site), (C.resetLayout hm).Holo (B+1) Y ((C.resetRay hm).test x) := by
    filter_upwards [((C.ordinaryAround y).mono_left hm).eventually hY] with x hx
    exact ⟨hx.analytic,hx.symmetric,hx.bounded,hx.rate⟩
  obtain ⟨T,_,hd,hT⟩ := (h.symm.fixed H).moving hA hp (C.resetBefore hm B)
    (fun _ => show -B < 1-B by linarith) tendsto_map hh
  refine ⟨h.moving T,?_,hT.mono (fun _ hx => hx.2),?_⟩
  · intro x
    rw [Moving.stage]
    change T.d x + 10*d ≤ 0
    rw [hd]
    change 1-B + 10*d ≤ 0
    linarith
  filter_upwards [hT,eventually_all.mpr (C.reset_scales hm)] with x hx he i
  change Real.exp (C.M.realPath (T.a x) (T.b x) i 0) = C.node i.rev.rev x.2
  rw [← h.realPath,hx.1,hx.2,Fin.rev_rev]
  exact he i

end Hilbert16.Insertion.System
