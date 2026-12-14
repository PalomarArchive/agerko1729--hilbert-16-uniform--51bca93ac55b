module

public import Hilbert16.Clearing
public import Hilbert16.Counting

@[expose] public section

/-!
# Finiteness of regular zeros of expressions in jets

The ambient variables of a regular system can have arbitrary dimension.
The argument of each basic function is a linear image of these variables.
Only this image is required to belong to the given domain.
-/

noncomputable section
open Set Function Filter Topology

namespace Hilbert16

variable {E Z A B C X Y P : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

def regularZeros (f : A → B) : Set A :=
  {x | f x = 0 ∧ Bijective (fderiv ℝ f x)}

omit [FiniteDimensional ℝ B] in
theorem regular_isolated {f : A → B} {x : A} (ha : AnalyticAt ℝ f x)
    (hx : x ∈ regularZeros f) : x ∈ isolatedZeros f := by
  have := FiniteDimensional.complete ℝ A
  let e := (LinearEquiv.ofBijective (fderiv ℝ f x).toLinearMap hx.2).toContinuousLinearEquiv
  have he : HasStrictFDerivAt f (e : A →L[ℝ] B) x := ha.hasStrictFDerivAt
  refine ⟨hx.1, he.eventually_left_inverse.mono fun u hu h => ?_⟩
  rw [h, ← hx.1, he.localInverse_apply_image] at hu
  exact hu.symm

structure JetDomain (D : Domain E) (h : E → Z) : Prop where
  analytic : AnalyticOnNhd ℝ h D.U
  margins : ∀ i, RationalJet h (ContinuousLinearMap.id ℝ E) D.U (D.g i)
  finite : ∀ {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    (π : A →L[ℝ] E) (f : A → B), JetPoly h π f → (π ⁻¹' D.U ∩ regularZeros f).Finite

variable {h : E → Z} {π : A →L[ℝ] E} {D : Domain E} {S : Set A} {f : A → B}

namespace RationalJet

theorem congr (hf : RationalJet h π S f) {g : A → B} (he : EqOn f g S) :
    RationalJet h π S g := by
  obtain ⟨a, b, ha, hb, hh⟩ := hf
  exact ⟨a, b, ha, hb, fun x hx => by rw [← he hx]; exact hh x hx⟩

theorem analytic (hf : RationalJet h π S f) {U : Set E} (hu : AnalyticOnNhd ℝ h U)
    (hs : IsOpen S) (hm : MapsTo π S U) : AnalyticOnNhd ℝ f S := by
  obtain ⟨a, b, ha, hb, he⟩ := hf
  intro x hx
  refine (((hb.analytic hu _ (hm hx)).inv (he x hx).1).smul (ha.analytic hu _ (hm hx))).congr ?_
  filter_upwards [hs.eventually_mem hx] with y hy
  change (b y)⁻¹ • a y = f y
  rw [← (he y hy).2, inv_smul_smul₀ (he y hy).1]

theorem smul {g : A → ℝ} (hg : RationalJet h π S g) (hf : RationalJet h π S f) :
    RationalJet h π S (fun x => g x • f x) :=
  bilin (ContinuousLinearMap.lsmul ℝ ℝ) hg hf

theorem clmComp {f : A → C →L[ℝ] X} {g : A → B →L[ℝ] C}
    (hf : RationalJet h π S f) (hg : RationalJet h π S g) :
    RationalJet h π S (fun x => (f x).comp (g x)) :=
  bilin (ContinuousLinearMap.compL ℝ B C X) hf hg

theorem clmProd {f : A → B →L[ℝ] C} {g : A → B →L[ℝ] X}
    (hf : RationalJet h π S f) (hg : RationalJet h π S g) :
    RationalJet h π S (fun x => (f x).prod (g x)) := by
  let i := ContinuousLinearMap.inl ℝ C X
  let j := ContinuousLinearMap.inr ℝ C X
  apply (((JetPoly.const i).rational.clmComp hf).add
    ((JetPoly.const j).rational.clmComp hg)).congr
  intro x _
  ext u <;> simp [i, j]

theorem det {f : A → B →L[ℝ] B} (hf : RationalJet h π S f) :
    RationalJet h π S (fun z => determinant (f z)) := by
  classical
  let b := Module.finBasis ℝ B
  have heq (z : A) : determinant (f z) = (LinearMap.toMatrix b b (f z).toLinearMap).det :=
    (LinearMap.det_toMatrix b _).symm
  have hsum {ι : Type} (s : Finset ι) {g : ι → A → ℝ}
      (hg : ∀ i, RationalJet h π S (g i)) :
      RationalJet h π S (fun x => ∑ i ∈ s, g i x) := by
    induction s using Finset.induction_on with
    | empty => exact (JetPoly.const 0).rational
    | insert i s h ih => simpa [Finset.sum_insert h] using (hg i).add ih
  have hprod {ι : Type} (s : Finset ι) {g : ι → A → ℝ}
      (hg : ∀ i, RationalJet h π S (g i)) :
      RationalJet h π S (fun x => ∏ i ∈ s, g i x) := by
    induction s using Finset.induction_on with
    | empty => exact (JetPoly.const 1).rational
    | insert i s h ih => simpa [Finset.prod_insert h] using (hg i).smul ih
  simp_rw [heq, Matrix.det_apply', LinearMap.toMatrix_apply]
  apply hsum
  intro σ
  apply smul (JetPoly.const _).rational
  apply hprod
  intro i
  exact linear (LinearMap.toContinuousLinearMap (b.coord (σ i)))
    (linear (ContinuousLinearMap.apply ℝ B (b i)) hf)

end RationalJet

section Substitution

variable {U : Set E} {V : Set A} {q : X →L[ℝ] A} {g : X → Y}
  (hu : AnalyticOnNhd ℝ h U) (hv : IsOpen V) (hm : MapsTo π V U) (hf : RationalJet h π V f)

include hu hv hm hf in
theorem Jet.substitute {j : A → C} (hj : Jet f j) : RationalJet h π V j := by
  induction hj with
  | base => exact hf
  | next hj hj' =>
    exact hj'.diff hu hv hm (fun x hx => (hj.analytic (hf.analytic hu hv hm) x hx).differentiableAt)

include hu hv hm hf in
theorem JetPoly.substitute (hg : JetPoly f q g) : RationalJet h (π.comp q) (q ⁻¹' V) g := by
  induction hg with
  | leaf hj => exact (hj.substitute hu hv hm hf).pull q
  | const b => exact (JetPoly.const b).rational
  | var => exact JetPoly.var.rational
  | add _ _ hi hj => exact hi.add hj
  | linear u _ hi => exact hi.linear u
  | bilin u _ _ hi hj => exact hi.bilin u hj

include hu hv hm hf in
theorem RationalJet.substitute {W : Set X} (hg : RationalJet f q W g) (hw : MapsTo q W V) :
    RationalJet h (π.comp q) W g := by
  obtain ⟨a,b,ha,hb,he⟩ := hg
  have hs : W ⊆ q ⁻¹' V := hw
  have ha' := (ha.substitute hu hv hm hf).mono hs
  have hb' := (hb.substitute hu hv hm hf).mono hs
  exact ((hb'.inv (fun x hx => (he x hx).1)).smul ha').congr fun x hx => by
    change (b x)⁻¹ • a x = g x
    rw [← (he x hx).2, inv_smul_smul₀ (he x hx).1]

end Substitution

namespace JetDomain

variable (J : JetDomain D h)

include J in
theorem rational_finite (hf : RationalJet h π S f)
    (hs : IsOpen S) (hm : MapsTo π S D.U) : (S ∩ regularZeros f).Finite := by
  have ha := hf.analytic J.analytic hs hm
  obtain ⟨p, b, hp, hb, he⟩ := hf
  refine (J.finite π p hp).subset ?_
  rintro x ⟨hx, h0, hi⟩
  have heq : p =ᶠ[𝓝 x] fun y => b y • f y :=
    (hs.eventually_mem hx).mono fun y hy => (he y hy).2.symm
  have hd := ((hb.analytic J.analytic x (hm hx)).differentiableAt.hasFDerivAt.fun_smul
      (ha x hx).differentiableAt.hasFDerivAt).congr_of_eventuallyEq heq
  have hd' : fderiv ℝ p x = b x • fderiv ℝ f x := by
    rw [hd.fderiv, h0]
    ext u
    simp
  refine ⟨hm hx, by rw [← (he x hx).2, h0, smul_zero], ?_⟩
  rw [hd']
  refine ⟨fun _ _ hxy => hi.1 (smul_right_injective B (he x hx).1 hxy), ?_⟩
  intro y
  obtain ⟨u, hu⟩ := hi.2 ((b x)⁻¹ • y)
  exact ⟨u, by simp [hu, (he x hx).1]⟩

include J in
theorem finiteRegularSystems {G : Datum P X Y} {q : P × X →L[ℝ] E}
    (hg : G.Presentation h q D.U) : G.FiniteRegularSystems := by
  intro M N T _ _ _ _ _ _ _ _ _ _ F hd hi
  obtain ⟨u, _, _, hr⟩ := hg.derived hd
  let i := ContinuousLinearMap.inr ℝ M N
  have hfin := J.rational_finite (hr.eqn.pull i) (F.dom.isOpen.preimage i.continuous)
    (fun _ hz => hr.maps hz)
  refine (hfin.image i).subset ?_
  rintro ⟨p, x⟩ hx
  have he : p = 0 := Subsingleton.elim _ _
  subst p
  refine ⟨x, ⟨hx.1, hx.2, ?_⟩, rfl⟩
  change Bijective (fderiv ℝ (fun z => F.f (0,z)) x)
  rw [← jac_eq (F.analytic _ hx.1)]
  exact hi 0 x hx

include J in
theorem finite_components {D' : Domain A} (hm : MapsTo π D'.U D.U)
    (hg : ∀ i, RationalJet h π D'.U (D'.g i)) (hf : RationalJet h π D'.U f)
    (hi : ∀ x ∈ D'.U, f x = 0 → Surjective (fderiv ℝ f x)) :
    Finite (ConnectedComponents {x // x ∈ D'.U ∧ f x = 0}) := by
  let p := ContinuousLinearMap.snd ℝ ℝ A
  let G : Datum ℝ A B := ⟨D'.pull p p.analyticAt, f ∘ p,
    fun z hz => (hf.analytic J.analytic D'.isOpen hm _ hz).comp (p.analyticAt _)⟩
  have hp : G.Presentation h (π.comp p) D.U :=
    ⟨J.analytic, fun _ hz => hm hz, hf.pull p, fun i => (hg i).pull p⟩
  have hG : G.FullRank := by
    intro z x hx
    rw [jac_eq (G.analytic _ hx.1)]
    exact hi x hx.1 hx.2
  obtain ⟨n, hn⟩ := G.counting_principle hG (J.finiteRegularSystems hp)
  exact ENat.card_lt_top.mp ((hn 0).trans_lt (ENat.natCast_lt_top n))

include J in
theorem of_rational {D' : Domain A} (hm : MapsTo π D'.U D.U) (hf : RationalJet h π D'.U f)
    (hg : ∀ i, RationalJet f (ContinuousLinearMap.id ℝ A) D'.U (D'.g i)) :
    JetDomain D' f := by
  refine ⟨hf.analytic J.analytic D'.isOpen hm, hg, ?_⟩
  intro X Y _ _ _ _ _ _ q g hg
  exact J.rational_finite (hg.substitute J.analytic D'.isOpen hm hf)
    (D'.isOpen.preimage q.continuous) (fun _ hx => hm hx)

include J in
theorem restrict {g : E → ℝ} (hg : RationalJet h (ContinuousLinearMap.id ℝ E) D.U g)
    (ha : AnalyticOnNhd ℝ g D.U) : JetDomain (D.restrict g ha) h := by
  have hs : (D.restrict g ha).U ⊆ D.U := inter_subset_left
  refine ⟨fun _ hx => J.analytic _ (hs hx), ?_, ?_⟩
  · intro i
    exact Fin.cases (hg.mono hs) (fun j => (J.margins j).mono hs) i
  · intro X Y _ _ _ _ _ _ q f hf
    exact (J.finite q f hf).subset fun _ hx => ⟨hs hx.1, hx.2⟩

end JetDomain
end Hilbert16
