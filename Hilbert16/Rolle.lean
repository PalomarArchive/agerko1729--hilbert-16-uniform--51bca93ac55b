module

public import Hilbert16.Rolle.Graph
public import Hilbert16.Bounded
public import Hilbert16.SmallSublevels
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-!
# Exponentials and logarithms with unbounded structural coordinates

For §3.7 we start with jets whose effective arguments stay in a
compact set of joint analyticity. Logarithms of positive functions
and exponentials can then be appended, one at a time, even if their
arguments diverge. The open domain carries rational margins throughout.
Deletion of the graph equation and the counting principle give regular
finiteness. The small-sublevel argument yields hereditary finiteness.
-/

noncomputable section
open Set Function Filter Topology

namespace Hilbert16.JetDomain

variable {A B E Z : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {D : Domain E} {h : E → Z} {g : E → ℝ}

/-- The initial effective arguments range over a compact set.
The domain itself can have unbounded structural coordinates. -/
theorem of_compact {K : Set A} {π : E →L[ℝ] A} {f : A → B}
    (hK : IsCompact K) (hf : AnalyticOnNhd ℝ f K) (hm : MapsTo π D.U K)
    (hh : RationalJet f π D.U h)
    (hg : ∀ i, RationalJet h (ContinuousLinearMap.id ℝ E) D.U (D.g i)) : JetDomain D h := by
  have ha := hh.analytic hf D.isOpen hm
  refine ⟨ha, hg, ?_⟩
  intro X Y _ _ _ _ _ _ q g hg
  obtain ⟨a, ha', he⟩ := (hg.substitute hf D.isOpen hm hh).clear
  refine (ha'.finite_isolated_zeros hK hf).subset ?_
  rintro z ⟨hz, hi⟩
  have heq := ((D.isOpen.preimage q.continuous).eventually_mem hz).mono he
  exact ⟨hm hz, (isolatedZeros_of_germ heq).mp (regular_isolated (hg.analytic ha z hz) hi)⟩

variable (J : JetDomain D h) (hg : RationalJet h (ContinuousLinearMap.id ℝ E) D.U g)

include J hg in
/-- Adjoin the logarithm of a positive rational expression. -/
theorem addLog (hp : ∀ x ∈ D.U, 0 < g x) :
    JetDomain D (fun x => (h x, Real.log (g x))) := by
  have hm : MapsTo (ContinuousLinearMap.id ℝ E) D.U D.U := fun _ hx => hx
  have ha := hg.analytic J.analytic D.isOpen hm
  have hd := hg.diff J.analytic D.isOpen hm (fun x hx => (ha x hx).differentiableAt)
  let w := fun x => Real.log (g x)
  let k := fun x => (g x)⁻¹ • fderiv ℝ g x
  have hk : RationalJet h (ContinuousLinearMap.id ℝ E) D.U k :=
    (hg.inv (fun x hx => (hp x hx).ne')).smul hd
  have hw (x : E) (hx : x ∈ D.U) : HasFDerivAt w (k x) x :=
    (ha x hx).differentiableAt.hasFDerivAt.log (hp x hx).ne'
  let H := fun z : E × ℝ => z.2 - w z.1
  have hw' : AnalyticOnNhd ℝ w D.U := fun x hx => (analyticAt_log (hp x hx)).comp (ha x hx)
  apply J.addIntegral
  refine ⟨hw', H, fun z hz => analyticAt_snd.sub ((hw' z.1 hz).comp analyticAt_fst),
    fun z => k z.1, hk.pull (ContinuousLinearMap.fst ℝ E ℝ),
    fun _ _ => sub_self _, hw, ?_⟩
  intro z hz
  have he : fderiv ℝ H z = ContinuousLinearMap.snd ℝ E ℝ -
      (k z.1).comp (ContinuousLinearMap.fst ℝ E ℝ) :=
    (hasFDerivAt_snd.sub ((hw z.1 hz).comp z hasFDerivAt_fst)).fderiv
  exact ⟨1, one_ne_zero, fun v => by rw [he, one_mul]; rfl⟩

include J hg in
/-- Adjoin the exponential of a rational expression. The first integral
is `y * exp (-g x) - 1`. Its differential is a nonzero multiple of
`dy - y • dg` everywhere on the enlarged domain. -/
theorem addExp : JetDomain D (fun x => (h x, Real.exp (g x))) := by
  have hm : MapsTo (ContinuousLinearMap.id ℝ E) D.U D.U := fun _ hx => hx
  have ha := hg.analytic J.analytic D.isOpen hm
  have hd := hg.diff J.analytic D.isOpen hm (fun x hx => (ha x hx).differentiableAt)
  let p := ContinuousLinearMap.fst ℝ E ℝ
  let q := ContinuousLinearMap.snd ℝ E ℝ
  let H := fun z : E × ℝ => z.2 * Real.exp (-g z.1) - 1
  let k := fun z : E × ℝ => z.2 • fderiv ℝ g z.1
  have hk : RationalJet h p (p ⁻¹' D.U) k :=
    (JetPoly.linear q JetPoly.var).rational.smul (hd.pull p)
  apply J.addIntegral
  refine ⟨fun x hx => (ha x hx).rexp', H, ?_, k, hk, ?_, ?_, ?_⟩
  · exact fun z hz =>
      (analyticAt_snd.mul ((ha z.1 hz).comp analyticAt_fst).neg.rexp').sub analyticAt_const
  · intro x _
    simp [H, ← Real.exp_add]
  · exact fun x hx => (ha x hx).differentiableAt.hasFDerivAt.exp
  · intro z hz
    have h' := ((ha z.1 hz).differentiableAt.hasFDerivAt.comp z p.hasFDerivAt).neg.exp
    have he := ((q.hasFDerivAt.mul h').sub_const 1).fderiv
    change fderiv ℝ H z = _ at he
    refine ⟨Real.exp (-g z.1), Real.exp_ne_zero _, fun v => ?_⟩
    rw [he]
    change z.2 * (Real.exp (-g z.1) * -(fderiv ℝ g z.1 v.1)) + Real.exp (-g z.1) * v.2 =
      Real.exp (-g z.1) * (v.2 - z.2 * fderiv ℝ g z.1 v.1)
    ring

end Hilbert16.JetDomain
