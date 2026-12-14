module

public import Hilbert16.Interior.SmallTube
public import Hilbert16.Rolle.JetDomain
public import Hilbert16.Bounded

@[expose] public section

/-!
# Uniform component bounds for singular fibres

Truncate at a barrier value R, relax the equations to an open
sublevel, and apply regular counting with zero equations. Every
finite selection of distinct components survives for sufficiently
large R and then sufficiently small positive sublevel width.
-/

noncomputable section
open Set Filter Function
open scoped Topology

namespace Hilbert16.Datum

variable {P X Y E Z : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

namespace Tube

abbrev Space (P X : Type) := (P × (ℝ × ℝ)) × X

def base : Space P X →L[ℝ] P × X :=
  ((ContinuousLinearMap.fst ℝ P _).comp (ContinuousLinearMap.fst ℝ _ X)).prod
    (ContinuousLinearMap.snd ℝ _ X)

def pars : Space P X →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.snd ℝ P _).comp (ContinuousLinearMap.fst ℝ _ X)

local notation "π₀" => base (P := P) (X := X)
local notation "π₁" => pars (P := P) (X := X)

variable (D : Datum P X Y)

def limit (z : Space P X) : ℝ := (π₁ z).1 - D.rho (π₀ z)
def width (z : Space P X) : ℝ := (π₁ z).2 - Domain.quad (D.f (π₀ z))

theorem expr_limit : Expr D π₀ (limit D) :=
  (Expr.linear ((ContinuousLinearMap.fst ℝ _ _).comp π₁) .var).sub
    (Expr.lift π₀ (fun w => ⟨((w.1,0),w.2),rfl⟩) (Expr.barrier (D := D)))

theorem expr_width : Expr D π₀ (width D) :=
  (Expr.linear ((ContinuousLinearMap.snd ℝ _ _).comp π₁) .var).sub
    (Expr.lift π₀ (fun w => ⟨((w.1,0),w.2),rfl⟩) (Expr.eqn (D := D)).quad)

def tube : Datum (P × (ℝ × ℝ)) X (Fin 0 → ℝ) where
  dom := ((D.dom.pull π₀ (π₀).analyticAt).restrict (limit D) (expr_limit D).analytic).restrict
    (width D) (fun z hz => (expr_width D).analytic z hz.1)
  f := fun _ => 0
  analytic := fun _ _ => analyticAt_const

theorem mem {p : P} {R t : ℝ} {x : X} : x ∈ (tube D).fibre (p,R,t) ↔
    (p,x) ∈ D.dom.U ∧ D.rho (p,x) < R ∧ Domain.quad (D.f (p,x)) < t := by
  change ((((p,x) ∈ D.dom.U ∧ 0 < R-D.rho (p,x)) ∧ 0 < t-Domain.quad (D.f (p,x))) ∧
    (0 : Fin 0 → ℝ) = 0) ↔ _
  simp only [sub_pos,and_true,and_assoc]

theorem rank : (tube D).FullRank := fun _ _ _ y => ⟨0,Subsingleton.elim _ y⟩

theorem presentation {h : E → Z} {π : P × X →L[ℝ] E} {U : Set E}
    (r : D.Presentation h π U) : (tube D).Presentation h (π.comp π₀) U := by
  have hs : (tube D).dom.U ⊆ π₀ ⁻¹' D.dom.U := fun _ hx => hx.1.1
  refine ⟨r.analytic, fun _ hz => r.maps (hs hz), (JetPoly.const _).rational, ?_⟩
  intro i
  refine Fin.cases ((r.expr (expr_width D)).mono hs) (fun j => ?_) i
  refine Fin.cases ((r.expr (expr_limit D)).mono hs) (fun k => ?_) j
  exact ((r.margins k).pull π₀).mono hs

theorem transfer (h : (tube D).ComponentBound) : D.ComponentBound := by
  classical
  obtain ⟨n,hn⟩ := h
  refine ⟨n,fun p => SmallTube.bound ?_⟩
  intro ι _ x hx
  obtain ⟨R,hR⟩ := (finite_range (fun i => D.rho (p,(x i).val))).bddAbove
  let K := {u | (p,u) ∈ D.dom.U ∧ D.rho (p,u) ≤ R+1}
  have hK : IsCompact K := by
    have ht := (D.slice p).compact_sublevel 0 (R+1)
    simp only [Domain.tilted,zero_apply,add_zero] at ht
    exact ht
  let f := fun u => Domain.quad (D.eqn p u)
  have hf : ContinuousOn f K := fun u hu =>
    ((Domain.analytic_quad _).comp (D.analytic_eqn p u hu.1)).continuousAt.continuousWithinAt
  let S := K ∩ f ⁻¹' Iic 0
  have hz : S ⊆ D.fibre p := by
    rintro u ⟨hu,he⟩
    have he' : Domain.quad (D.f (p,u)) = 0 := le_antisymm he (sq_nonneg _)
    refine ⟨hu.1,?_⟩
    simpa [Domain.quad] using he'
  have hb (i) : D.rho (p,(x i).val) < R+1 := (hR (mem_range_self i)).trans_lt (lt_add_one R)
  have h0 (i) : f (x i).val = 0 := by simp [f,eqn,Domain.quad,(x i).property.2]
  let y : ι → S := fun i => ⟨(x i).val,⟨(x i).property.1,(hb i).le⟩,(h0 i).le⟩
  have hy : Injective (fun i => ConnectedComponents.mk (y i)) := by
    intro i j he
    exact hx (ConnectedComponents.coe_eq_coe'.mpr ((continuous_inclusion hz).mapsTo_connectedComponent _
      (ConnectedComponents.coe_eq_coe'.mp he)))
  let T := fun t => (tube D).fibre (p,R+1,t)
  have ht (t) : T t ⊆ K ∩ f ⁻¹' Iio t := by
    intro w hw
    obtain ⟨hu,hr,hw⟩ := (mem D).mp hw
    exact ⟨⟨hu,hr.le⟩,hw⟩
  have he : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i j, i ≠ j → ∀ a b : T t,
      a.val = (x i).val → b.val = (x j).val → ConnectedComponents.mk a ≠ ConnectedComponents.mk b := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    exact (SmallTube.stable hK hf (hy.ne hij)).mono fun t h _ => h _ (ht t)
  obtain ⟨t,hpos,hsep⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
    (he.filter_mono nhdsWithin_le_nhds)).exists
  let w : ι → T t := fun i => ⟨(x i).val,(mem D).mpr ⟨(x i).property.1,hb i,(h0 i).trans_lt hpos⟩⟩
  have hw : Injective (fun i => ConnectedComponents.mk (w i)) := by
    intro i j he
    by_contra hij
    exact hsep i j hij (w i) (w j) rfl rfl he
  have h' := (ENat.card_le_card_of_injective hw).trans (hn _)
  rw [ENat.card_eq_coe_fintype_card] at h'
  exact_mod_cast h'

end Tube

variable {D : Datum P X Y} {h : E → Z} {π : P × X →L[ℝ] E} {U : Set E}

/-- The fibres may be singular or unbounded. -/
theorem Presentation.bound_of_jetDomain {G : Domain E}
    (r : D.Presentation h π G.U) (hh : JetDomain G h) : D.ComponentBound :=
  Tube.transfer D ((Tube.tube D).counting_principle (Tube.rank D)
    (hh.finiteRegularSystems (Tube.presentation D r)))

/-- Compact control of the basic arguments over the domain suffices. -/
theorem Presentation.bound_of_compact {K : Set E} (r : D.Presentation h π U)
    (hK : IsCompact K) (hh : AnalyticOnNhd ℝ h K) (hm : MapsTo π D.dom.U K) :
    D.ComponentBound :=
  Tube.transfer D ((Tube.tube D).counting_of_HF (Tube.rank D)
    ((Tube.presentation D r).HF_of_compact hK hh (fun _ hz => hm hz.1.1.1)))

end Hilbert16.Datum
