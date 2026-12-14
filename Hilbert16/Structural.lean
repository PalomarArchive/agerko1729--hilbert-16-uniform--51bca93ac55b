module

public import Hilbert16.Rolle

@[expose] public section

/-!
# Convergent effective arguments

Proposition 3.23. Expressions may use finitely many real exponentials
and logarithms of rational expressions in jets of earlier functions.
The original open domain need not be admissible. Denominators and
positive logarithm arguments become margins on a larger admissible
domain. Only the initial effective arguments are required to converge.
-/

noncomputable section
open Set Function Filter Topology

namespace Hilbert16

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A finite program. Each exponential or logarithm appends a channel
to the vector of available functions, and the final output can use
arbitrary finite jets. Inverses and log arguments are valid everywhere
on the declared domain. -/
inductive Structural (U : Set E) :
    {A B : Type} → [NormedAddCommGroup A] → [NormedSpace ℝ A] → [FiniteDimensional ℝ A] →
    [NormedAddCommGroup B] → [NormedSpace ℝ B] → [FiniteDimensional ℝ B] →
    (E → A) → (E → B) → Prop where
  | stop {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
      [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
      {h : E → A} {f : E → B} (hf : RationalJet h (ContinuousLinearMap.id ℝ E) U f) :
      Structural U h f
  | exp {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
      [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
      {h : E → A} {g : E → ℝ} {f : E → B}
      (hg : RationalJet h (ContinuousLinearMap.id ℝ E) U g)
      (hf : Structural U (fun x => (h x, Real.exp (g x))) f) : Structural U h f
  | log {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
      [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
      {h : E → A} {g : E → ℝ} {f : E → B}
      (hg : RationalJet h (ContinuousLinearMap.id ℝ E) U g)
      (hp : ∀ x ∈ U, 0 < g x)
      (hf : Structural U (fun x => (h x, Real.log (g x))) f) : Structural U h f

namespace Structural

variable {A B C X Y : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {D : Domain E} {U : Set E} {a : E → A} {f : E → B} {h : E → C}

/-- Extend a rational expression from a subset, cutting the admissible
domain only by nonvanishing of its denominator. -/
private theorem extend (J : JetDomain D h)
    (hf : RationalJet h (ContinuousLinearMap.id ℝ E) (U ∩ D.U) f) :
    ∃ (D' : Domain E) (g : E → B), D'.U ⊆ D.U ∧ U ∩ D.U ⊆ D'.U ∧ JetDomain D' h ∧
      RationalJet h (ContinuousLinearMap.id ℝ E) D'.U g ∧ EqOn g f (U ∩ D'.U) := by
  obtain ⟨n, d, hn, hd, he⟩ := hf
  let δ := fun x => d x * d x
  have hδ : JetPoly h (ContinuousLinearMap.id ℝ E) δ := hd.mul hd
  let D' := D.restrict δ (hδ.analytic J.analytic)
  have hs : D'.U ⊆ D.U := inter_subset_left
  have hs' : U ∩ D.U ⊆ D'.U := fun x hx => ⟨hx.2, mul_self_pos.mpr (he x hx).1⟩
  have hne : ∀ x ∈ D'.U, d x ≠ 0 := fun _ hx => mul_self_pos.mp hx.2
  refine ⟨D', _, hs, hs', J.restrict hδ.rational _, (hd.rational.inv hne).smul hn.rational, ?_⟩
  intro x hx
  change (d x)⁻¹ • n x = f x
  rw [← (he x ⟨hx.1, hs hx.2⟩).2, inv_smul_smul₀ (hne _ hx.2)]

private theorem substitute {g : E → B} (J : JetDomain D h) (hU : IsOpen U)
    (hr : RationalJet h (ContinuousLinearMap.id ℝ E) (U ∩ D.U) a)
    (hg : RationalJet a (ContinuousLinearMap.id ℝ E) U g) :
    RationalJet h (ContinuousLinearMap.id ℝ E) (U ∩ D.U) g :=
  RationalJet.substitute J.analytic (hU.inter D.isOpen) (fun _ hx => hx.2)
    hr (hg.mono inter_subset_left) (fun _ hx => hx)

private theorem accumulate {g g' : E → ℝ} {D' : Domain E} (hs : D'.U ⊆ D.U)
    (hr : RationalJet h (ContinuousLinearMap.id ℝ E) (U ∩ D.U) a)
    (J' : JetDomain D' (fun x => (h x, g' x))) (he : EqOn g' g (U ∩ D'.U)) :
    RationalJet (fun x => (h x, g' x)) (ContinuousLinearMap.id ℝ E)
      (U ∩ D'.U) (fun x => (a x, g x)) := by
  let H := fun x => (h x, g' x)
  have hh : RationalJet H (ContinuousLinearMap.id ℝ E) D'.U h :=
    (JetPoly.linear (ContinuousLinearMap.fst ℝ C ℝ) (JetPoly.leaf Jet.base)).rational
  have hg : RationalJet H (ContinuousLinearMap.id ℝ E) (U ∩ D'.U) g' :=
    (JetPoly.linear (ContinuousLinearMap.snd ℝ C ℝ) (JetPoly.leaf Jet.base)).rational
  have ha : RationalJet H (ContinuousLinearMap.id ℝ E) (U ∩ D'.U) a :=
    RationalJet.substitute J'.analytic D'.isOpen (fun _ hx => hx) hh
      (hr.mono (inter_subset_inter_right U hs)) (fun _ hx => hx.2)
  exact ha.pair (hg.congr he)

theorem finite (hf : Structural U a f) (hU : IsOpen U) (J : JetDomain D h)
    (ha : RationalJet h (ContinuousLinearMap.id ℝ E) (U ∩ D.U) a) :
    ((U ∩ D.U) ∩ isolatedZeros f).Finite := by
  induction hf generalizing C D with
  | stop hg =>
    obtain ⟨n, hn, he⟩ := (substitute J hU ha hg).clear
    refine (J.isolated_finite hn).subset ?_
    rintro z ⟨hz, hi⟩
    exact ⟨hz.2, (isolatedZeros_of_germ (((hU.inter D.isOpen).eventually_mem hz).mono he)).mp hi⟩
  | exp hg _ ih =>
    obtain ⟨D', k, hs, ht, J', hk, he⟩ := extend J (substitute J hU ha hg)
    have J'' := J'.addExp hk
    have hx := accumulate hs ha J'' (fun _ hx => congrArg Real.exp (he hx))
    exact (ih J'' hx).subset fun _ hu => ⟨⟨hu.1.1, ht hu.1⟩, hu.2⟩
  | log hg hp _ ih =>
    obtain ⟨D', k, hs, ht, J', hk, he⟩ := extend J (substitute J hU ha hg)
    have hak := hk.analytic J'.analytic D'.isOpen (fun _ hx => hx)
    let G := D'.restrict k hak
    have hGD : G.U ⊆ D'.U := inter_subset_left
    have JG : JetDomain G (fun x => (h x, Real.log (k x))) :=
      (J'.restrict hk hak).addLog (hk.mono hGD) (fun _ hx => hx.2)
    have hx := accumulate (hGD.trans hs) ha JG (fun _ hx => congrArg Real.log (he ⟨hx.1, hGD hx.2⟩))
    refine (ih JG hx).subset ?_
    rintro z ⟨hz, hi⟩
    have hpos : 0 < k z := by rw [he ⟨hz.1, ht hz⟩]; exact hp z hz.1
    exact ⟨⟨hz.1, ht hz, hpos⟩, hi⟩

private def whole (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Domain E where
  U := univ
  isOpen := isOpen_univ
  size := 0
  g := Fin.elim0
  positive i := Fin.elim0 i
  analytic i := Fin.elim0 i
  complete _ _ := by simp

/-- The ambient domain can be arbitrary. All isolated solutions whose
initial effective arguments are sufficiently close to an analytic
extension point lie in one finite set. -/
theorem finite_near {π : E →L[ℝ] X} {b : X → Y} {x : X}
    (hf : Structural U a f) (hU : IsOpen U) (ha : RationalJet b π U a)
    (hb : AnalyticAt ℝ b x) :
    ∃ V ∈ 𝓝 x, ((U ∩ π ⁻¹' V) ∩ isolatedZeros f).Finite := by
  let e := Domain.coords X
  have hn : ∀ᶠ u in 𝓝 (e x), AnalyticAt ℝ b (e.symm u) :=
    e.symm.continuous.continuousAt.eventually (by simpa using hb.eventually_analyticAt)
  obtain ⟨r, hr, hh⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hn
  let K := e.symm '' Metric.closedBall (e x) r
  have hK : IsCompact K := (isCompact_closedBall _ _).image e.symm.continuous
  have haK : AnalyticOnNhd ℝ b K := by rintro _ ⟨y, hy, rfl⟩; exact hh hy
  let V := {y | Domain.quad (y - x) < r ^ 2}
  have hv : V ∈ 𝓝 x := by
    have hc : Continuous (fun y : X => Domain.quad (y - x)) := by
      unfold Domain.quad
      fun_prop
    exact (isOpen_lt hc continuous_const).mem_nhds (by simpa [Domain.quad] using sq_pos_of_pos hr)
  obtain ⟨p, q, hp, hq, hval⟩ := ha
  let H := fun z => (p z, q z)
  let G := fun z => r ^ 2 - Domain.quad (π z - x)
  have hG : JetPoly H (ContinuousLinearMap.id ℝ E) G :=
    (JetPoly.const _).sub (((JetPoly.linear π JetPoly.var).sub (JetPoly.const x)).quad)
  have hGa : AnalyticOnNhd ℝ G univ := fun z _ =>
    analyticAt_const.sub ((Domain.analytic_quad _).comp ((π.analyticAt z).sub analyticAt_const))
  let D := (whole E).restrict G hGa
  have hD : D.U = π ⁻¹' V := by ext z; simp [D, Domain.restrict, whole, G, V]
  have hm : MapsTo π D.U K := by
    intro z hz
    rw [hD] at hz
    refine ⟨e (π z), ?_, e.symm_apply_apply _⟩
    rw [Metric.mem_closedBall, dist_eq_norm, ← map_sub]
    exact ((sq_lt_sq₀ (norm_nonneg _) hr.le).mp hz).le
  have J : JetDomain D H := by
    apply JetDomain.of_compact hK haK hm (hp.pair hq).rational
    exact Fin.cases hG.rational (fun i => Fin.elim0 i)
  have hp' : JetPoly H (ContinuousLinearMap.id ℝ E) p :=
    JetPoly.linear (ContinuousLinearMap.fst ℝ A ℝ) (JetPoly.leaf Jet.base)
  have hq' : JetPoly H (ContinuousLinearMap.id ℝ E) q :=
    JetPoly.linear (ContinuousLinearMap.snd ℝ A ℝ) (JetPoly.leaf Jet.base)
  refine ⟨V, hv, ?_⟩
  rw [← hD]
  exact hf.finite hU J ⟨p, q, hp', hq', fun z hz => hval z hz.1⟩

/-- Proposition 3.23 for a finite differential expression with structural
logarithms and exponentials. The sequence can already be a subsequence.
The graph variables, multipliers and reciprocal values can diverge. -/
theorem finite_of_convergent {π : E →L[ℝ] X} {b : X → Y} {x : X}
    (hf : Structural U a f) (hU : IsOpen U) (ha : RationalJet b π U a)
    (z : ℕ → E) (hz : ∀ i, z i ∈ U ∩ isolatedZeros f)
    (hx : Tendsto (π ∘ z) atTop (𝓝 x)) (hb : AnalyticAt ℝ b x) : (range z).Finite := by
  obtain ⟨V, hV, hfin⟩ := hf.finite_near hU ha hb
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hx hV)
  refine (((finite_Iio N).image z).union hfin).subset ?_
  rintro _ ⟨i, rfl⟩
  rcases lt_or_ge i N with h | h
  · exact Or.inl ⟨i, h, rfl⟩
  · exact Or.inr ⟨⟨(hz i).1, hN i h⟩, (hz i).2⟩

end Structural
end Hilbert16
