module

public import Hilbert16.Flags.ReadAxis

@[expose] public section

/-! Elimination along arbitrary ordinary directions before
backgrounds are computed. Each direction either preserves all
dependent scales or is recorded by a dependent logarithm. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Box.GermRing
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {A : B.Axis} {K F : B.Scalar} {u : A.rest.Scalar} {H : StateGraph D A.rest}

lemma IndependentBG.linked (h : G.IndependentBG) : ∃ bg, G.Linked bg := by
  have ht : Tendsto Prod.snd B.nearby (𝓝 B.b) := Box.tendsto_nearby tendsto_snd (.of_forall fun _ => continuousAt_snd)
  have he (i) : ∃ g : ComplexSpace B.Y → ℂ, AnalyticAt ℂ g (incline B.Y B.b) ∧
      ∀ᶠ w in B.nearby, D.M.dep i → g (incline B.Y w.2) = D.bg i (G.state w) := by
    by_cases hi : D.M.dep i
    · obtain ⟨v,hv,ha⟩ := h i hi
      obtain ⟨g,hg,he⟩ := extend_local hv
      exact ⟨g,hg,((ht.eventually he).and ha).mono fun w he _ => he.1.trans (congrArg Complex.ofReal he.2.symm)⟩
    exact ⟨fun _ => 0,analyticAt_const,.of_forall fun _ h => (hi h).elim⟩
  choose bg ha he using he
  exact ⟨bg,fun i _ => ha i,eventually_all.mpr he⟩

def AffineAxis (G : StateGraph D B) (A : B.Axis) :=
  ∀ i,D.M.dep i → ∃ (s : A.E → ℝ) (c : ℝ), AnalyticAt ℝ s A.b ∧
    ∀ᶠ w in B.nearby,D.bg i (G.state w) = s (A.coords w.2).1 + c * (A.coords w.2).2

def FlatAxis (G : StateGraph D B) (A : B.Axis) :=
  ∀ i,D.M.dep i → ∃ s : A.E → ℝ, AnalyticAt ℝ s A.b ∧
    ∀ᶠ w in B.nearby,D.bg i (G.state w) = s (A.coords w.2).1

theorem AffineAxis.split (h : G.AffineAxis A) : G.ReadAxis A ∨ G.FlatAxis A := by
  by_cases he : G.ReadAxis A
  · exact Or.inl he
  right
  intro i hi
  obtain ⟨s,c,hs,hc⟩ := h i hi
  have hz : c = 0 := by
    by_contra hn
    apply he
    refine ⟨i,hi,fun z => (z.2 - s z.1) * c⁻¹,(analyticAt_snd.sub (hs.comp_of_eq (x := (A.b,D.bg i G.c)) analyticAt_fst rfl)).mul analyticAt_const,?_⟩
    filter_upwards [hc] with w hc
    rw [hc,add_sub_cancel_left]
    field_simp
  exact ⟨s,hs,by simpa only [hz,zero_mul,add_zero] using hc⟩

lemma coords_put (A : B.Axis) (w) : A.coords (A.put w).2 = (w.1.2,w.2) := by
  simp [Box.Axis.coords,Box.Axis.put,Box.Axis.read]

theorem FlatAxis.projects (h : G.FlatAxis A) (hr : A.RootGraph K u)
    (he : H.push =ᶠ[A.rest.nearby] G.push ∘ A.plan u) : G.Projects H ∧ H.IndependentBG := by
  have hv (i : Fin (D.n+1)) (hi : D.M.dep i) :
      ∃ s : A.E → ℝ, AnalyticAt ℝ s A.b ∧
        (∀ᶠ w in A.rest.nearby ×ˢ 𝓝 A.t, D.bg i (G.state (A.put w)) = s w.1.2) ∧
        D.bg i ∘ H.state =ᶠ[A.rest.nearby] s ∘ Prod.snd := by
    obtain ⟨s,hs,hq⟩ := h i hi
    have ht := (A.put_nearby.eventually hq).mono fun w hw => hw.trans (congrArg (s ∘ Prod.fst) (coords_put A w))
    exact ⟨s,hs,ht,(he.fun_comp (D.bg i ∘ Prod.snd)).trans ((tendsto_id.prodMk hr.near_limit).eventually ht)⟩
  refine ⟨?_,fun i hi => let ⟨s,hs,hv⟩ := hv i hi; ⟨s,hs,hv.2⟩⟩
  have ha (i : Fin (D.n+1)) : ∀ᶠ w in A.rest.nearby ×ˢ 𝓝 A.t, D.M.dep i →
      D.bg i (G.state (A.put w)) = D.bg i (H.state w.1) := by
    by_cases hi : D.M.dep i
    · obtain ⟨s,hs,hg,hh⟩ := hv i hi
      exact (hg.and (tendsto_fst.eventually hh)).mono fun w he _ => he.1.trans he.2.symm
    exact .of_forall fun _ h => (hi h).elim
  filter_upwards [eventually_all.mpr ha,tendsto_fst.eventually he] with w ha he i
  have hx := congrArg Prod.fst he.symm
  exact System.same_nodes (p := G.push (A.put w)) (q := H.push w.1) hx ha i.rev

end Hilbert16.Insertion.StateGraph



