module

public import Hilbert16.Rolle.Curve

@[expose] public section

/-!
# Adjoining the graph of a first integral

We record a graph slope rational in the original independent jets and
the new coordinate. The vanishing of a global analytic first integral
on the graph allows us to delete the graph equation. All higher jets
are reconstructed on the graph by the chain rule.
-/

noncomputable section
open Set Function Filter Topology

namespace Hilbert16

variable {X Y E Z : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

structure FirstIntegral (D : Domain E) (h : E → Z) (w : E → ℝ) where
  analytic : AnalyticOnNhd ℝ w D.U
  H : E × ℝ → ℝ
  analyticH : AnalyticOnNhd ℝ H (Prod.fst ⁻¹' D.U)
  slope : E × ℝ → E →L[ℝ] ℝ
  rational : RationalJet h (ContinuousLinearMap.fst ℝ E ℝ) (Prod.fst ⁻¹' D.U) slope
  vanishes : ∀ x ∈ D.U, H (x, w x) = 0
  derivative : ∀ x ∈ D.U, HasFDerivAt w (slope (x, w x)) x
  row : ∀ z : E × ℝ, z.1 ∈ D.U →
    ∃ c : ℝ, c ≠ 0 ∧ ∀ v, fderiv ℝ H z v = c * (v.2 - slope z v.1)

variable {D : Domain E} {h : E → Z} {w : E → ℝ}
  (J : JetDomain D h) (L : FirstIntegral D h w)

namespace FirstIntegral

include J L in
theorem jet_lift {j : E → Y} (hj : Jet (fun x => (h x, w x)) j) :
    ∃ F : E × ℝ → Y, RationalJet h (ContinuousLinearMap.fst ℝ E ℝ) (Prod.fst ⁻¹' D.U) F ∧
      ∀ x ∈ D.U, F (x, w x) = j x := by
  let p := ContinuousLinearMap.fst ℝ E ℝ
  let U := p ⁻¹' D.U
  have hU : IsOpen U := D.isOpen.preimage p.continuous
  have hm : MapsTo p U D.U := fun _ hx => hx
  induction hj with
  | base =>
    refine ⟨fun z => (h z.1, z.2), ?_, fun _ _ => rfl⟩
    exact ((JetPoly.leaf Jet.base).pair
      (JetPoly.linear (ContinuousLinearMap.snd ℝ E ℝ) JetPoly.var)).rational
  | @next B _ _ _ j hj ih =>
    obtain ⟨F, hF, he⟩ := ih
    have ha := hF.analytic J.analytic hU hm
    have hd := hF.diff J.analytic hU hm (fun z hz => (ha z hz).differentiableAt)
    let R := fun z => (ContinuousLinearMap.id ℝ E).prod (L.slope z)
    have hr : RationalJet h p U R := (JetPoly.const _).rational.clmProd L.rational
    refine ⟨fun z => (fderiv ℝ F z).comp (R z), hd.clmComp hr, fun x hx => ?_⟩
    have he' : j =ᶠ[𝓝 x] fun y => F (y, w y) :=
      (D.isOpen.eventually_mem hx).mono fun y hy => (he y hy).symm
    have hgraph : HasFDerivAt (fun y => (y, w y)) (R (x, w x)) x :=
      (hasFDerivAt_id x).prodMk (L.derivative x hx)
    exact (((ha (x, w x) hx).differentiableAt.hasFDerivAt.comp x hgraph).congr_of_eventuallyEq
      he').fderiv.symm

include J L in
theorem lift {π : X →L[ℝ] E} {f : X → Y} (hf : JetPoly (fun x => (h x, w x)) π f) :
    ∃ F : X × ℝ → Y, RationalJet h (π.comp (ContinuousLinearMap.fst ℝ X ℝ))
      {z | π z.1 ∈ D.U} F ∧ ∀ x, π x ∈ D.U → F (x, w (π x)) = f x := by
  induction hf with
  | leaf hj =>
    obtain ⟨F, hF, he⟩ := L.jet_lift J hj
    let q := π.prodMap (ContinuousLinearMap.id ℝ ℝ)
    exact ⟨F ∘ q, hF.pull q, fun x hx => he (π x) hx⟩
  | const b => exact ⟨fun _ => b, (JetPoly.const b).rational, fun _ _ => rfl⟩
  | var =>
    exact ⟨Prod.fst, (JetPoly.linear (ContinuousLinearMap.fst ℝ X ℝ) JetPoly.var).rational,
      fun _ _ => rfl⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨F, hF, he⟩ := ih₁
    obtain ⟨G, hG, he'⟩ := ih₂
    exact ⟨_, hF.add hG, fun x hx => congrArg₂ (· + ·) (he x hx) (he' x hx)⟩
  | linear u _ ih =>
    obtain ⟨F, hF, he⟩ := ih
    exact ⟨_, hF.linear u, fun x hx => congrArg u (he x hx)⟩
  | bilin u _ _ ih₁ ih₂ =>
    obtain ⟨F, hF, he⟩ := ih₁
    obtain ⟨G, hG, he'⟩ := ih₂
    exact ⟨_, hF.bilin u hG, fun x hx => congrArg₂ (fun a b => u a b) (he x hx) (he' x hx)⟩

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
private theorem graph_bijective (A : X × ℝ →L[ℝ] Y) (B : X →L[ℝ] ℝ)
    (h : Bijective (A.comp ((ContinuousLinearMap.id ℝ X).prod B))) :
    Bijective (A.prod (ContinuousLinearMap.snd ℝ X ℝ - B.comp (ContinuousLinearMap.fst ℝ X ℝ))) := by
  let F := A.prod (ContinuousLinearMap.snd ℝ X ℝ - B.comp (ContinuousLinearMap.fst ℝ X ℝ))
  change Bijective F
  have hv (x : X) (t : ℝ) : F (x, B x + t) = (A (x, B x) + A (0, t), t) := by
    change (A (x, B x + t), B x + t - B x) = _
    rw [← map_add]
    simp
  constructor
  · change Injective F.toLinearMap
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨x, t⟩ he
    have ht : t = B x := sub_eq_zero.mp (congrArg Prod.snd he)
    have hx : A (x, t) = 0 := congrArg Prod.fst he
    subst t
    have hx' : x = 0 := h.1 (by rw [map_zero]; exact hx)
    simp [hx']
  · rintro ⟨y, t⟩
    obtain ⟨x, hx⟩ := h.2 (y - A (0, t))
    change A (x, B x) = _ at hx
    exact ⟨(x, B x + t), by rw [hv, hx, sub_add_cancel]⟩

include J L in
theorem finite {π : X →L[ℝ] E} {f : X → Y} (hf : JetPoly (fun x => (h x, w x)) π f) :
    (π ⁻¹' D.U ∩ regularZeros f).Finite := by
  let p := π.comp (ContinuousLinearMap.fst ℝ X ℝ)
  let q := π.prodMap (ContinuousLinearMap.id ℝ ℝ)
  let g := L.H ∘ q
  let U := p ⁻¹' D.U
  let l := fun z => ContinuousLinearMap.snd ℝ X ℝ - (L.slope (q z)).comp p
  obtain ⟨F, hF, he⟩ := L.lift J hf
  have hl : RationalJet h p U l := by
    have hs : RationalJet h p U (L.slope ∘ q) := L.rational.pull q
    exact (JetPoly.const _).rational.sub (hs.clmComp (JetPoly.const _).rational)
  have hg : AnalyticOnNhd ℝ g U := fun z hz => (L.analyticH (q z) hz).comp (q.analyticAt z)
  have hd (z : X × ℝ) (hz : z ∈ U) : ∃ c : ℝ, c ≠ 0 ∧ fderiv ℝ g z = c • l z := by
    obtain ⟨c, hc, he⟩ := L.row (q z) hz
    refine ⟨c, hc, ?_⟩
    rw [show fderiv ℝ g z = (fderiv ℝ L.H (q z)).comp q from
      ((L.analyticH (q z) hz).differentiableAt.hasFDerivAt.comp z q.hasFDerivAt).fderiv]
    exact ContinuousLinearMap.ext fun u => he (q u)
  have ht := J.finite_transverse hF hl hg hd
  refine (ht.image Prod.fst).subset ?_
  rintro x ⟨hx, h0, hi⟩
  let z := (x, w (π x))
  have hz : z ∈ U := hx
  refine ⟨z, ⟨hx, (he x hx).trans h0, L.vanishes (π x) hx, ?_⟩, rfl⟩
  have ha := hF.analytic J.analytic (D.isOpen.preimage p.continuous) (fun _ hu => hu)
  let B := (L.slope (q z)).comp π
  have hb : HasFDerivAt (fun y => (y, w (π y))) ((ContinuousLinearMap.id ℝ X).prod B) x :=
    (hasFDerivAt_id x).prodMk ((L.derivative (π x) hx).comp x π.hasFDerivAt)
  have heq : f =ᶠ[𝓝 x] fun y => F (y, w (π y)) :=
    ((D.isOpen.preimage π.continuous).eventually_mem hx).mono fun y hy => (he y hy).symm
  have hder := (((ha z hz).differentiableAt.hasFDerivAt.comp x hb).congr_of_eventuallyEq heq).fderiv
  rw [hder] at hi
  exact graph_bijective (fderiv ℝ F z) B hi

end FirstIntegral

include J L in
/-- Closure under adjoining the graph of a first integral. -/
theorem JetDomain.addIntegral : JetDomain D (fun x => (h x, w x)) := by
  let f := fun x => (h x, w x)
  have hf : AnalyticOnNhd ℝ f D.U := fun x hx => (J.analytic x hx).prod (L.analytic x hx)
  have hr : RationalJet f (ContinuousLinearMap.id ℝ E) D.U h :=
    (JetPoly.linear (ContinuousLinearMap.fst ℝ Z ℝ) (JetPoly.leaf Jet.base)).rational
  refine ⟨hf, ?_, fun π f hp => L.finite J hp⟩
  intro i
  exact RationalJet.substitute hf D.isOpen (show MapsTo (ContinuousLinearMap.id ℝ E) D.U D.U
    from fun _ hx => hx) hr (J.margins i) (fun _ hx => hx)

end Hilbert16
