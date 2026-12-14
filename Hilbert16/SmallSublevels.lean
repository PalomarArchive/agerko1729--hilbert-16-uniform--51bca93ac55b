module

public import Hilbert16.Rolle.JetDomain

@[expose] public section

/-!
# From regular systems to arbitrary isolated zeros

For a class closed under the differential operations of §3, finiteness
of all square regular systems also bounds isolated solutions of singular
systems. Count components of the strict sublevel sets q(f(x)) < t,
with no equations and one parameter. A sphere around each of finitely
many selected isolated zeros separates it from all other zeros at
every sufficiently small positive t.
-/

noncomputable section
open Set Function Filter
open scoped Topology

namespace Hilbert16

variable {E Z A B P X Y : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

namespace SmallSublevels

variable (D : Domain A) (f : A → B) (hf : AnalyticOnNhd ℝ f D.U)

def gap (z : ℝ × A) : ℝ := z.1 - Domain.quad (f z.2)

def system : Datum ℝ A (Fin 0 → ℝ) where
  dom := (D.pull Prod.snd (fun _ => analyticAt_snd)).restrict (gap f)
    (fun z hz => analyticAt_fst.sub ((Domain.analytic_quad _).comp ((hf z.2 hz).comp analyticAt_snd)))
  f := fun _ => 0
  analytic := fun _ _ => analyticAt_const

omit [FiniteDimensional ℝ A] in
theorem mem_fibre {t : ℝ} {x : A} :
    x ∈ (system D f hf).fibre t ↔ x ∈ D.U ∧ Domain.quad (f x) < t := by
  change ((x ∈ D.U ∧ 0 < t - Domain.quad (f x)) ∧ (0 : Fin 0 → ℝ) = 0) ↔ _
  simp only [sub_pos, and_true]

include hf in
theorem separate_one {x : A} (hx : x ∈ D.U ∩ isolatedZeros f) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z w : (system D f hf).fibre t, z.val = x → f w.val = 0 →
      ConnectedComponents.mk w = ConnectedComponents.mk z → w = z := by
  obtain ⟨r,hr,hu⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((D.isOpen.eventually_mem hx.1).and hx.2.2)
  have hs : ∀ᶠ t in 𝓝 (0:ℝ), ∀ y ∈ Metric.sphere x r, t < Domain.quad (f y) := by
    apply (isCompact_sphere x r).eventually_forall_of_forall_eventually
    intro y hy
    obtain ⟨hyU,hy0⟩ := hu (Metric.sphere_subset_closedBall hy)
    have hne : f y ≠ 0 := by
      intro h
      rw [hy0 h, Metric.mem_sphere, dist_self] at hy
      exact hr.ne hy
    have hp : 0 < Domain.quad (f y) := by
      unfold Domain.quad
      exact sq_pos_of_pos (norm_pos_iff.mpr ((Domain.coords B).map_ne_zero_iff.mpr hne))
    have hc : ContinuousAt (fun z : ℝ × A => Domain.quad (f z.2)) (0,y) :=
      ((Domain.analytic_quad _).comp ((hf y hyU).comp (x := ((0:ℝ),y)) analyticAt_snd)).continuousAt
    exact continuousAt_fst.eventually_lt hc hp
  filter_upwards [hs] with t ht z w hzx hw he
  suffices h : w.val ∈ Metric.closedBall x r by
    exact Subtype.ext ((hu h).2 hw |>.trans hzx.symm)
  by_contra! hh
  have hd : r ≤ dist w.val x := le_of_not_ge hh
  have hc : Continuous (fun v : (system D f hf).fibre t => dist v.val x) :=
    continuous_subtype_val.dist continuous_const
  obtain ⟨u,_,heq⟩ := isPreconnected_connectedComponent.intermediate_value
    mem_connectedComponent (ConnectedComponents.coe_eq_coe'.mp he) hc.continuousOn
    (show r ∈ Icc (dist z.val x) (dist w.val x) by simpa [hzx] using And.intro hr.le hd)
  exact (ht u.val heq).not_gt ((mem_fibre D f hf).mp u.property).2

theorem finite (hb : (system D f hf).ComponentBound) :
    (D.U ∩ isolatedZeros f).Finite := by
  classical
  obtain ⟨N,hN⟩ := hb
  by_contra hi
  obtain ⟨s,hs,hn⟩ := (show (D.U ∩ isolatedZeros f).Infinite from hi).exists_subset_card_eq (N+1)
  have H : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x : ↥s, ∀ z w : (system D f hf).fibre t,
      z.val = x.val → f w.val = 0 → ConnectedComponents.mk w = ConnectedComponents.mk z → w = z :=
    eventually_all.mpr fun x => separate_one D f hf (hs x.property)
  obtain ⟨t,ht,hsep⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
    (H.filter_mono nhdsWithin_le_nhds)).exists
  let j : ↥s → (system D f hf).fibre t := fun x => ⟨x.val, (mem_fibre D f hf).mpr
    ⟨(hs x.property).1, by simpa [Domain.quad, (hs x.property).2.1] using ht⟩⟩
  have hinj : Injective (fun x => ConnectedComponents.mk (j x)) := by
    intro x y h
    have he := hsep y (j y) (j x) rfl (hs x.property).2.1 h
    exact Subtype.ext (congrArg (fun v : (system D f hf).fibre t => v.val) he)
  have h := (ENat.card_le_card_of_injective hinj).trans (hN t)
  rw [ENat.card_eq_coe_fintype_card, Fintype.card_coe] at h
  have : s.card ≤ N := by exact_mod_cast h
  omega

end SmallSublevels

variable {h : E → Z} {π : A →L[ℝ] E} {D : Domain E} {f : A → B}

theorem JetPoly.quad (hf : JetPoly h π f) : JetPoly h π (fun z => Domain.quad (f z)) := by
  let hg := JetPoly.linear (Domain.coords B).toContinuousLinearMap hf
  have H := JetPoly.bilin (innerSL ℝ) hg hg
  change JetPoly h π (fun z => inner ℝ (Domain.coords B (f z)) (Domain.coords B (f z))) at H
  simp only [real_inner_self_eq_norm_sq] at H
  exact H

/-- Only *regular* jet equations are assumed finite in `JetDomain`. -/
theorem JetDomain.isolated_finite (J : JetDomain D h) (hf : JetPoly h π f) :
    (π ⁻¹' D.U ∩ isolatedZeros f).Finite := by
  let U := D.pull π π.analyticAt
  have ha : AnalyticOnNhd ℝ f U.U := hf.analytic J.analytic
  let S := SmallSublevels.system U f ha
  let p := ContinuousLinearMap.snd ℝ ℝ A
  have hv : JetPoly h (π.comp p) (SmallSublevels.gap f) :=
    (JetPoly.linear (ContinuousLinearMap.fst ℝ ℝ A) .var).sub (hf.quad.pull p)
  have hp : S.Presentation h (π.comp p) D.U := by
    refine ⟨J.analytic, fun _ hz => hz.1, (JetPoly.const _).rational, ?_⟩
    intro i
    refine Fin.cases hv.rational (fun i => ?_) i
    exact ((J.margins i).pull (π.comp p)).mono (fun _ hz => hz.1)
  have hr : S.FullRank := fun _ _ _ y => ⟨0, Subsingleton.elim _ y⟩
  exact SmallSublevels.finite U f ha (S.counting_principle hr (J.finiteRegularSystems hp))

theorem JetDomain.hereditary (J : JetDomain D h) {G : Datum P X Y} {q : P × X →L[ℝ] E}
    (hg : G.Presentation h q D.U) : G.HF := by
  intro M N T _ _ _ _ _ _ _ _ _ F hd
  obtain ⟨u,_,_,hr⟩ := hg.derived hd
  obtain ⟨a,ha,he⟩ := hr.clear
  rw [he]
  exact (J.isolated_finite ha).subset fun _ hz => ⟨hr.maps hz.1, hz.2⟩

end Hilbert16
