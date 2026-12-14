module

public import Hilbert16.Flags.Intrinsic.OneField

@[expose] public section

/-! Analytic substitution at a finite limiting tuple reduces to
finitely many regular scalar solves. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph.Recipe
open Elimination Box.GermRing
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {R : B.GermRing} (F : Recipe) {I : Type} [Fintype I] [DecidableEq I]
  {U : B.X × B.Y → I → ℝ} {b : I → ℝ} {s : B.Y × (I → ℝ) → ℝ}

private def replace (i : I) (x : (B.Y × ℝ) × (I → ℝ)) :=
  (x.1.1,fun j => if j = i then x.1.2 else x.2 j)

private lemma analytic_replace (i : I) (x : (B.Y × ℝ) × (I → ℝ)) :
    AnalyticAt ℝ (replace (B:=B) i) x := by
  apply (analyticAt_fst.comp analyticAt_fst).prod
  refine AnalyticAt.pi (fun j => ?_)
  split
  · exact analyticAt_snd.comp analyticAt_fst
  exact ((ContinuousLinearMap.proj j : (I → ℝ) →L[ℝ] ℝ).analyticAt _).comp analyticAt_snd

private def subsetValue (k : Finset I) (b : I → ℝ) (s : B.Y × (I → ℝ) → ℝ) (U : B.X × B.Y → I → ℝ) : B.Scalar :=
  fun x => s (x.2,fun i => if i ∈ k then U x i else b i)

private theorem partial_tuple (k : Finset I) (hr : F.valid G R) (h : ∀ i,(fun x => U x i) ∈ R.full)
    (ht : Tendsto U B.ranges (𝓝 b)) (hs : AnalyticAt ℝ s (B.b,b)) :
    ∃ S,F.valid G S ∧ R.full ≤ S.full ∧ subsetValue k b s U ∈ S.full := by
  induction k using Finset.induction generalizing B with
  | empty =>
    have ha : AnalyticAt ℝ (fun y => s (y,b)) B.b :=
      hs.comp_of_eq (analyticAt_id.prod analyticAt_const : AnalyticAt ℝ (fun y => (y,b)) B.b) rfl
    refine ⟨R,hr,le_rfl,?_⟩
    rw [show subsetValue ∅ b s U = (fun y => s (y,b)) ∘ Prod.snd by ext x;simp [subsetValue]]
    exact F.read hr ha
  | insert i k hi ih =>
    let P := Parameter.fixed (b i)
    obtain ⟨V,hV,hp⟩ := F.with_trial hr (b i)
    have he : replace (B:=B) i ((P.box B).b,b) = (B.b,b) := by
      refine Prod.ext rfl ?_
      ext j
      change (if j = i then b i else b j) = b j
      split <;> simp_all
    obtain ⟨W,hW,hv,hw⟩ := ih (B:=P.box B) (U:=U ∘ P.old B) hV (fun j => hp _ (h j))
      (ht.comp (P.goes B)) (hs.comp_of_eq (analytic_replace i _) he)
    obtain ⟨S,hS,hr,hz⟩ := F.solve_one hW (fun j hj => hv (hp j hj)) (h i) (tendsto_pi_nhds.mp ht i)
    refine ⟨S,hS,hr,Box.GermRing.congr (hz _ hw) (.of_forall fun x => ?_)⟩
    change s (x.2,fun j => if j = i then U x i else if j ∈ k then U x j else b j) = _
    apply congrArg s
    refine Prod.ext rfl ?_
    ext j
    by_cases hj : j = i <;> simp [hj]

omit [DecidableEq I] in
theorem tuple {s : (I → ℝ) → ℝ} (hr : F.valid G R) (h : ∀ i,(fun x => U x i) ∈ R.full)
    (ht : Tendsto U B.ranges (𝓝 b)) (hs : AnalyticAt ℝ s b) :
    ∃ S,F.valid G S ∧ R.full ≤ S.full ∧ s ∘ U ∈ S.full := by
  classical
  obtain ⟨S,hS,hR,hv⟩ := F.partial_tuple Finset.univ hr h ht
    (hs.comp_of_eq (analyticAt_snd : AnalyticAt ℝ Prod.snd (B.b,b)) rfl)
  exact ⟨S,hS,hR,Box.GermRing.congr hv (.of_forall fun x => by simp [subsetValue])⟩

end Hilbert16.Insertion.StateGraph.Recipe
