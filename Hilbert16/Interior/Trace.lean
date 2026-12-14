module

public import Hilbert16.Interior.Domain
public import Hilbert16.Assembly.System

@[expose] public section

/-!
# Pullback of a scalar transfer to a physical passage

The coefficient of the enlarged system is analytic where it
is used. Its trajectories are a physical arc paired with the
computed state and the same arc paired with its physical state.
Uniqueness proves exact matching, including for a nonlinear
state change and a variable speed of the normalized clock.
-/

namespace Hilbert16.Interior

open Dulac Filter Set Function
open scoped Topology

noncomputable section

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

structure Change (F : P × Plane → ℝ) (p : P × ℝ) (V : Plane → Plane) (U : Set Plane)
    (x y : Plane) (out : ℝ) where
  clock : Plane → ℝ
  state : Plane → ℝ
  speed : Plane → ℝ
  init : clock x = 0
  stop : clock y = 1
  input : state x = p.2
  output : state y = out
  av : AnalyticOnNhd ℝ V U
  ac : AnalyticOnNhd ℝ clock U
  aspeed : AnalyticOnNhd ℝ speed U
  ast : DifferentiableOn ℝ state U
  increasing : ∀ q ∈ U, 0 ≤ speed q
  velocity : ∀ q ∈ U, fderiv ℝ clock q (V q) = speed q
  equation : ∀ q ∈ U, clock q ∈ Time →
    fderiv ℝ state q (V q) = F (p.1,clock q,state q) * speed q ∧
    AnalyticAt ℝ F (p.1,clock q,state q)

variable {F : P × Plane → ℝ} {p : P × ℝ} {V : Plane → Plane} {U : Set Plane}
  {x y : Plane} {out : ℝ}

/-- Comparison on a prefix of a normalized physical passage. -/
theorem trace_prefix {γ : ℝ → Plane} {T : ℝ} {speed clock : Plane → ℝ} {u : ℝ → ℝ}
    (hp : p ∈ valid F) (av : AnalyticOnNhd ℝ V U) (ac : AnalyticOnNhd ℝ clock U)
    (aspeed : AnalyticOnNhd ℝ speed U) (h₀ : clock (γ 0) = 0) (hu₀ : u 0 = p.2)
    (h : ∀ t ∈ Icc 0 T, HasDerivAt γ (V (γ t)) t ∧ γ t ∈ U)
    (hc : ∀ t ∈ Icc 0 T, HasDerivAt (clock ∘ γ) (speed (γ t)) t)
    (hi : ∀ t ∈ Icc 0 T, clock (γ t) ∈ Time)
    (hu : ∀ t ∈ Icc 0 T, HasDerivAt u (F (p.1,clock (γ t),u t)*speed (γ t)) t ∧
      AnalyticAt ℝ F (p.1,clock (γ t),u t)) :
    ∀ t ∈ Icc 0 T, u t = solution F p (clock (γ t)) := by
  let c := clock ∘ γ
  let z := solution F p
  have hz : Solves F p z := solves hp
  let H := fun w : Plane × ℝ => (V w.1,F (p.1,clock w.1,w.2)*speed w.1)
  let G := fun v : ℝ × (Plane × ℝ) => H v.2
  have hG (q : Plane) (s : ℝ) (hq : q ∈ U) (ha : AnalyticAt ℝ F (p.1,clock q,s)) :
      AnalyticAt ℝ G (0,q,s) := by
    have hh : AnalyticAt ℝ H (q,s) :=
      ((av q hq).comp_of_eq analyticAt_fst rfl).prod
        ((ha.comp_of_eq (analyticAt_const.prod
          (((ac q hq).comp_of_eq analyticAt_fst rfl).prod analyticAt_snd)) rfl).mul
            ((aspeed q hq).comp_of_eq analyticAt_fst rfl))
    exact hh.comp_of_eq analyticAt_snd rfl
  have ha (t) (ht : t ∈ Icc 0 T) : GermFlow.Solution G 0 (fun t => (γ t,u t)) t :=
    ⟨(h t ht).1.prodMk (hu t ht).1,hG _ _ (h t ht).2 (hu t ht).2⟩
  have hb (t) (ht : t ∈ Icc 0 T) : GermFlow.Solution G 0 (fun t => (γ t,z (c t))) t := by
    obtain ⟨hd,hu⟩ := h t ht
    obtain ⟨hE,hF⟩ := hz.2 _ (hi t ht)
    exact ⟨hd.prodMk (hE.comp t (hc t ht)),hG _ _ hu hF⟩
  have hinit : (γ 0,u 0) = (γ 0,z (c 0)) := by rw [show c 0 = 0 from h₀,hz.1,hu₀]
  exact fun _ ht => congrArg Prod.snd (GermFlow.Solution.unique ha hb hinit ht)

theorem Change.trace (D : Change F p V U x y out) (ho : IsOpen U) (hp : p ∈ valid F)
    {γ : ℝ → Plane} {T : ℝ} (hT : 0 ≤ T) (hx : γ 0 = x) (hy : γ T = y)
    (h : ∀ t ∈ Icc 0 T, HasDerivAt γ (V (γ t)) t ∧ γ t ∈ U) :
    ∀ t ∈ Icc 0 T, D.state (γ t) = solution F p (D.clock (γ t)) := by
  let c := D.clock ∘ γ
  have hc (t) (ht : t ∈ Icc 0 T) : HasDerivAt c (D.speed (γ t)) t := by
    have hd := (D.ac _ (h t ht).2).differentiableAt.hasFDerivAt.comp_hasDerivAt t (h t ht).1
    rwa [D.velocity _ (h t ht).2] at hd
  have hm : MonotoneOn c (Icc 0 T) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (hc t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hc t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => (hc t (interior_subset ht)).deriv.symm ▸ D.increasing _ (h t (interior_subset ht)).2)
  have h₀ : c 0 = 0 := by simp [c,hx,D.init]
  have h₁ : c T = 1 := by simp [c,hy,D.stop]
  have hi (t) (ht : t ∈ Icc 0 T) : c t ∈ Time :=
    ⟨h₀ ▸ hm (left_mem_Icc.mpr hT) ht ht.1,h₁ ▸ hm ht (right_mem_Icc.mpr hT) ht.2⟩
  refine trace_prefix (u := D.state ∘ γ) hp D.av D.ac D.aspeed h₀ (by simp [hx,D.input]) h hc hi ?_
  intro t ht
  obtain ⟨hd,hu⟩ := h t ht
  obtain ⟨hE,hF⟩ := D.equation _ hu (hi t ht)
  have hv := (D.ast.differentiableAt (ho.mem_nhds hu)).hasFDerivAt.comp_hasDerivAt t hd
  rw [hE] at hv
  exact ⟨hv,hF⟩

theorem Change.exact_match (D : Change F p V U x y out) (ho : IsOpen U) (hp : p ∈ valid F)
    (h : Surface.Runs V U x y) : endpoint F p = out := by
  obtain ⟨T,γ,hT,hx,hy,hd⟩ := h
  have he := D.trace ho hp hT.le hx hy hd T (right_mem_Icc.mpr hT.le)
  rw [hy,D.stop,D.output] at he
  exact he.symm

end
end Hilbert16.Interior
