module

public import Hilbert16.Rolle.JetDomain

@[expose] public section

/-!
# Deleting one scalar equation

Suppose the differential of the scalar equation is a nowhere-zero
multiple of a row rational in independent jets. Restricting by the
determinant of the augmented system uses only this row. On the
remaining regular curve the scalar function is one-to-one on each
connected component.
-/

noncomputable section
open Set Function Filter Topology

namespace Hilbert16

variable {X Y E Z : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

theorem injective_on_curve {U : Set X} (hU : IsOpen U) {f : X → Y} {g : X → ℝ}
    (hf : AnalyticOnNhd ℝ f U) (hg : AnalyticOnNhd ℝ g U)
    (hi : ∀ x ∈ U, f x = 0 → Bijective ((fderiv ℝ f x).prod (fderiv ℝ g x)))
    {x y : {x // x ∈ U ∧ f x = 0}} (hc : ConnectedComponents.mk x = ConnectedComponents.mk y)
    (he : g x.val = g y.val) : x = y := by
  let W : Set (ℝ × X) := Prod.snd ⁻¹' U
  let F : ℝ × X → Y × ℝ := fun z => (f z.2, g z.2 - z.1)
  have hw : IsOpen W := hU.preimage continuous_snd
  have hF : ∀ z ∈ W, ContDiffAt ℝ 1 F z := by
    intro z hz
    exact (((hf _ hz).comp analyticAt_snd).prod
      (((hg _ hz).comp analyticAt_snd).sub analyticAt_fst)).contDiffAt
  have hj : ∀ z ∈ {z | z ∈ W ∧ F z = 0},
      Bijective (fderiv ℝ (fun x => F (z.1,x)) z.2) := by
    intro z hz
    have hd := ((hf _ hz.1).differentiableAt.hasFDerivAt.prodMk
      ((hg _ hz.1).differentiableAt.hasFDerivAt.sub_const z.1)).fderiv
    change Bijective (fderiv ℝ (fun x => (f x, g x - z.1)) z.2)
    rw [hd]
    exact hi _ hz.1 (congrArg Prod.fst hz.2)
  let j : {x // x ∈ U ∧ f x = 0} → {z // z ∈ W ∧ F z = 0} :=
    fun x => ⟨(g x.val, x.val), x.property.1, Prod.ext x.property.2 (sub_self _)⟩
  have hjc : Continuous j := by
    have h : Continuous (fun x : {x // x ∈ U ∧ f x = 0} => g x.val) :=
      continuous_iff_continuousAt.mpr fun x =>
        (hg _ x.property.1).continuousAt.comp continuous_subtype_val.continuousAt
    exact (h.prodMk continuous_subtype_val).subtype_mk _
  have hxy : j x ∈ connectedComponent (j y) :=
    hjc.image_connectedComponent_subset y (mem_image_of_mem j (ConnectedComponents.coe_eq_coe'.mp hc))
  have h := regular_curve_injective hw hF hj (j x) (j y)
    (ConnectedComponents.coe_eq_coe'.mpr hxy) he
  exact Subtype.ext (congrArg (fun z => z.val.2) h)

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
private theorem prod_row_scale (A : X →L[ℝ] Y) (l : X →L[ℝ] ℝ) {c : ℝ} (hc : c ≠ 0)
    (hb : Bijective (A.prod l)) : Bijective (A.prod (c • l)) := by
  constructor
  · intro x y h
    apply hb.1
    have h₁ : A x = A y := congrArg Prod.fst h
    have h₂ : c * l x = c * l y := congrArg Prod.snd h
    exact Prod.ext h₁ (mul_left_cancel₀ hc h₂)
  · rintro ⟨y, t⟩
    obtain ⟨x, hx⟩ := hb.2 (y, c⁻¹ * t)
    have h₁ : A x = y := congrArg Prod.fst hx
    refine ⟨x, Prod.ext h₁ ?_⟩
    change c * l x = t
    rw [show l x = c⁻¹ * t from congrArg Prod.snd hx, mul_inv_cancel_left₀ hc]

/-- A fixed level of a first integral has finitely many transverse
intersections with the equations rational in jets. -/
theorem JetDomain.finite_transverse {D : Domain E} {h : E → Z} (J : JetDomain D h)
    {π : X →L[ℝ] E} {f : X → Y} {g : X → ℝ} {l : X → X →L[ℝ] ℝ}
    (hf : RationalJet h π (π ⁻¹' D.U) f) (hl : RationalJet h π (π ⁻¹' D.U) l)
    (hg : AnalyticOnNhd ℝ g (π ⁻¹' D.U))
    (hd : ∀ x ∈ π ⁻¹' D.U, ∃ c : ℝ, c ≠ 0 ∧ fderiv ℝ g x = c • l x) :
    {x | π x ∈ D.U ∧ f x = 0 ∧ g x = 0 ∧ Bijective ((fderiv ℝ f x).prod (l x))}.Finite := by
  let A := fun x => (fderiv ℝ f x).prod (l x)
  let S := {x | π x ∈ D.U ∧ f x = 0 ∧ g x = 0 ∧ Bijective (A x)}
  change S.Finite
  rcases S.eq_empty_or_nonempty with he | ⟨a, ha⟩
  · rw [he]; exact finite_empty
  let e := ((LinearEquiv.ofBijective (A a).toLinearMap ha.2.2.2).toContinuousLinearEquiv).symm
  let D₀ := D.pull π π.analyticAt
  have hm : MapsTo π D₀.U D.U := fun _ hx => hx
  have hf' := hf.analytic J.analytic D₀.isOpen hm
  have hA : RationalJet h π D₀.U A :=
    (hf.diff J.analytic D₀.isOpen hm (fun x hx => (hf' _ hx).differentiableAt)).clmProd hl
  let d := fun x => determinant ((A x).comp e.toContinuousLinearMap)
  have hd' : RationalJet h π D₀.U d := (hA.clmComp (JetPoly.const _).rational).det
  let d₂ := fun x => d x ^ 2
  have hd₂ : RationalJet h π D₀.U d₂ := by simpa [d₂, pow_two] using hd'.smul hd'
  let D₁ := D₀.restrict d₂ (hd₂.analytic J.analytic D₀.isOpen hm)
  have hsub : D₁.U ⊆ D₀.U := inter_subset_left
  have hj : ∀ x ∈ D₁.U, Bijective (A x) := by
    intro x hx
    have he : Bijective ((A x).comp e.toContinuousLinearMap) :=
      (determinant_ne_zero _).mp (sq_pos_iff.mp hx.2)
    refine ⟨?_, fun y => ?_⟩
    · intro u v huv
      obtain ⟨u, rfl⟩ := e.surjective u
      obtain ⟨v, rfl⟩ := e.surjective v
      exact congrArg e (he.1 huv)
    · obtain ⟨u, hu⟩ := he.2 y
      exact ⟨e u, hu⟩
  let Q := {x | x ∈ D₁.U ∧ f x = 0}
  have hQ : S ⊆ Q := by
    rintro x ⟨hx, h0, _, hb⟩
    exact ⟨⟨hx, sq_pos_iff.mpr ((determinant_ne_zero _).mpr (hb.comp e.bijective))⟩, h0⟩
  have hmargin (i) : RationalJet h π D₁.U (D₁.g i) := by
    exact Fin.cases (hd₂.mono hsub) (fun j => ((J.margins j).pull π).mono hsub) i
  have : Finite (ConnectedComponents Q) := by
    apply J.finite_components (fun _ hx => hm (hsub hx)) hmargin (hf.mono hsub)
    intro x hx _ y
    obtain ⟨u, hu⟩ := (hj x hx).2 (y, 0)
    exact ⟨u, congrArg Prod.fst hu⟩
  have hi : ∀ x ∈ D₁.U, f x = 0 → Bijective ((fderiv ℝ f x).prod (fderiv ℝ g x)) := by
    intro x hx _
    obtain ⟨c, hc, heq⟩ := hd x (hsub hx)
    rw [heq]
    exact prod_row_scale _ _ hc (hj x hx)
  let j : S → ConnectedComponents Q := fun x => ConnectedComponents.mk ⟨x.val, hQ x.property⟩
  have hinj : Injective j := by
    intro x y he
    have hu := injective_on_curve D₁.isOpen (fun _ hx => hf' _ (hsub hx))
      (fun _ hx => hg _ (hsub hx)) hi he (x.property.2.2.1.trans y.property.2.2.1.symm)
    exact Subtype.ext (congrArg (fun u : Q => u.val) hu)
  exact Set.finite_coe_iff.mp (Finite.of_injective j hinj)

end Hilbert16
