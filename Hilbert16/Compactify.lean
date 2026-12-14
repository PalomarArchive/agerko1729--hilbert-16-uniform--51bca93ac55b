module

public import Hilbert16.LocalZeros

@[expose] public section

/-!
# Compactifying polynomial coordinates (§3.7)

Keep the effective argument πz. Replace the free vector z by
(s,v) = (1/(1+q(z)),s z), with q a positive definite quadratic
form. These coordinates are bounded. For s ≠ 0 the two polynomial
graph equations recover z uniquely. Multiplying any polynomial
in jets by a fixed power of s gives an analytic function near
the whole compactified set, including s = 0. This argument does
not compactify any divergent analytic transfer.
-/

noncomputable section
open Set Filter Function
open scoped Topology

namespace Hilbert16.Compactify

variable {E Z A B : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]

theorem quad_smul (a : ℝ) (z : A) : Domain.quad (a • z) = a ^ 2 * Domain.quad z := by
  simp [Domain.quad, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

def scale (z : A) : ℝ := (1 + Domain.quad z)⁻¹

theorem scale_pos (z : A) : 0 < scale z := by unfold scale Domain.quad; positivity

theorem scale_eq (z : A) : scale z * (1 + Domain.quad z) = 1 :=
  inv_mul_cancel₀ (by unfold Domain.quad; positivity)

def lift (π : A →L[ℝ] E) (z : A) : E × ℝ × A := (π z, scale z, scale z • z)

def decode (u : E × ℝ × A) : A := u.2.1⁻¹ • u.2.2

omit [FiniteDimensional ℝ E] in
theorem decode_lift (π : A →L[ℝ] E) (z : A) : decode (lift π z) = z := by
  simp [decode, lift, (scale_pos z).ne']

def graph (π : A →L[ℝ] E) (u : E × ℝ × A) : E × ℝ :=
  (π u.2.2 - u.2.1 • u.1, u.2.1 ^ 2 + Domain.quad u.2.2 - u.2.1)

omit [FiniteDimensional ℝ E] in
theorem analytic_graph (π : A →L[ℝ] E) (u : E × ℝ × A) : AnalyticAt ℝ (graph π) u := by
  have hs : AnalyticAt ℝ (fun x : E × ℝ × A => x.2.1) u := analyticAt_fst.comp analyticAt_snd
  have hv : AnalyticAt ℝ (fun x : E × ℝ × A => x.2.2) u := analyticAt_snd.comp analyticAt_snd
  exact (((π.analyticAt _).comp hv).sub (hs.smul analyticAt_fst)).prod
    (((hs.fun_pow 2).add ((Domain.analytic_quad _).comp hv)).sub hs)

omit [FiniteDimensional ℝ E] in
theorem graph_lift (π : A →L[ℝ] E) (z : A) : graph π (lift π z) = 0 := by
  apply Prod.ext
  · simp [graph, lift]
  · change scale z ^ 2 + Domain.quad (scale z • z) - scale z = 0
    rw [quad_smul]
    linear_combination scale z * scale_eq z

omit [FiniteDimensional ℝ E] in
theorem lift_decode (π : A →L[ℝ] E) (u : E × ℝ × A)
    (hs : u.2.1 ≠ 0) (hg : graph π u = 0) : lift π (decode u) = u := by
  obtain ⟨x,s,v⟩ := u
  change s ≠ 0 at hs
  have hp : π v = s • x := sub_eq_zero.mp (congrArg Prod.fst hg)
  have ht : s ^ 2 + Domain.quad v - s = 0 := congrArg Prod.snd hg
  have hq : scale (s⁻¹ • v) = s := by
    have he : 1 + Domain.quad (s⁻¹ • v) = s⁻¹ := by
      rw [quad_smul]
      field_simp
      linarith
    simp [scale, he]
  simp [lift, decode, hq, hp, hs]

def box (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (K : Set E) : Set (E × ℝ × A) :=
  K ×ˢ Icc 0 1 ×ˢ ((Domain.coords A) ⁻¹' Metric.closedBall 0 1)

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem compact_box {K : Set E} (hk : IsCompact K) : IsCompact (box A K) :=
  hk.prod (isCompact_Icc.prod
    ((Domain.coords A).toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _)))

omit [FiniteDimensional ℝ E] in
theorem lift_mem {π : A →L[ℝ] E} {z : A} {K : Set E} (hz : π z ∈ K) : lift π z ∈ box A K := by
  have hq : 0 ≤ Domain.quad z := sq_nonneg _
  have hs := scale_pos z
  have hle : scale z ≤ 1 := by nlinarith only [scale_eq z, hq, hs]
  refine ⟨hz, ⟨hs.le, hle⟩, mem_closedBall_zero_iff.mpr ?_⟩
  have ht := congrArg Prod.snd (graph_lift π z)
  change scale z ^ 2 + ‖Domain.coords A (scale z • z)‖ ^ 2 - scale z = 0 at ht
  change ‖Domain.coords A (scale z • z)‖ ≤ 1
  nlinarith only [ht, hle, sq_nonneg (scale z)]

/-- Homogenization in the unbounded variables. The effective argument
is left unchanged. The nonnegative integer k depends on the expression. -/
theorem homogenize {h : E → Z} {π : A →L[ℝ] E} {f : A → B} {K : Set E}
    (hf : JetPoly h π f) (hh : AnalyticOnNhd ℝ h K) :
    ∃ (k : ℕ) (g : E × ℝ × A → B), AnalyticOnNhd ℝ g (box A K) ∧
      ∀ z, g (lift π z) = scale z ^ k • f z := by
  have hs (k : ℕ) (x : E × ℝ × A) : AnalyticAt ℝ (fun y : E × ℝ × A => y.2.1 ^ k) x :=
    (analyticAt_fst.comp analyticAt_snd).fun_pow k
  induction hf with
  | @leaf B _ _ _ f hj =>
    exact ⟨0,fun u => f u.1,fun u hu => (hj.analytic hh _ hu.1).comp analyticAt_fst,
      fun z => by simp [lift]⟩
  | const b => exact ⟨0,fun _ => b,fun _ _ => analyticAt_const,fun _ => by simp⟩
  | var => exact ⟨1,fun u => u.2.2,fun _ _ => analyticAt_snd.comp analyticAt_snd,
      fun _ => by simp [lift]⟩
  | linear v _ ih =>
    obtain ⟨k,g,hg,he⟩ := ih
    exact ⟨k,v ∘ g,fun u hu => (v.analyticAt _).comp (hg u hu),fun z => by simp [he]⟩
  | add _ _ ih1 ih2 =>
    obtain ⟨k,f,hf,h₁⟩ := ih1
    obtain ⟨l,g,hg,h₂⟩ := ih2
    refine ⟨k+l,fun u => u.2.1 ^ l • f u + u.2.1 ^ k • g u,
      fun u hu => ((hs l u).smul (hf u hu)).add ((hs k u).smul (hg u hu)),?_⟩
    intro z
    dsimp only
    rw [h₁,h₂,pow_add,smul_add,smul_smul,smul_smul]
    simp only [lift,mul_comm]
  | bilin v _ _ ih1 ih2 =>
    obtain ⟨k,f,hf,h₁⟩ := ih1
    obtain ⟨l,g,hg,h₂⟩ := ih2
    refine ⟨k+l,fun u => v (f u) (g u),fun u hu => analytic_bilin v (hf u hu) (hg u hu),?_⟩
    intro z
    dsimp only
    rw [h₁,h₂,pow_add,map_smul v,smul_apply,map_smul,smul_smul]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ B] in
/-- The graph equations prevent a free homogenizing coordinate
from destroying isolation. -/
theorem lift_isolated {f : A → B} {π : A →L[ℝ] E} {g : E × ℝ × A → B} {k : ℕ}
    (he : ∀ z, g (lift π z) = scale z ^ k • f z) {z : A} (hz : z ∈ isolatedZeros f) :
    lift π z ∈ isolatedZeros (fun u => (graph π u, g u)) := by
  have hs : (lift π z).2.1 ≠ 0 := (scale_pos z).ne'
  have hcont : ContinuousAt decode (lift π z) :=
    ((continuous_snd.fst.continuousAt).inv₀ hs).smul continuous_snd.snd.continuousAt
  have hd : Tendsto decode (𝓝 (lift π z)) (𝓝 z) := by simpa only [decode_lift] using hcont.tendsto
  refine ⟨Prod.ext (graph_lift π z) (by simp [he, hz.1]),?_⟩
  filter_upwards [continuous_snd.fst.continuousAt.eventually_ne hs, hd.eventually hz.2]
    with u hu hi heq
  have he' := lift_decode π u hu (congrArg Prod.fst heq)
  have hg : g u = 0 := congrArg Prod.snd heq
  rw [← he', he, smul_eq_zero] at hg
  exact he'.symm.trans (congrArg (lift π) (hi (hg.resolve_left (pow_ne_zero _ (scale_pos _).ne'))))

end Hilbert16.Compactify
