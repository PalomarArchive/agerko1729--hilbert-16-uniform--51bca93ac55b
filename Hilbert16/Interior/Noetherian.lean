module

public import Hilbert16.Interior.Division
public import Hilbert16.Interior.GermReduction
public import Hilbert16.LocalZeros

@[expose] public section

/-!
# Noetherianity of ordinary real analytic germs

Choose a nonzero germ in an ideal, then choose a vertical
line along which it remains nonzero. Weierstrass division
reduces arbitrary elements modulo this germ to polynomials
of bounded degree over the ring in one fewer variable.
-/

noncomputable section
open Set Function Filter
open scoped Topology
namespace Hilbert16.Flags.AnalyticGerm

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {a : E}

private theorem fg_coordinates {I : Ideal (RealGerm a)} {g : RealGerm a} (hg : g ∈ I)
    [IsNoetherianRing (RealGerm (0 : F))]
    {v : F × ℝ → E} {w : E → F × ℝ}
    (hv : AnalyticAt ℝ v 0) (hv₀ : v 0 = a) (hw : AnalyticAt ℝ w a) (hw₀ : w a = 0)
    (he : ∀ z, v (w z) = z) (ho : ¬ (fun t : ℝ => g.rep (v (0,t))) =ᶠ[𝓝 0] 0) : I.FG := by
  obtain ⟨m,hm⟩ := Weierstrass.divide_germ (a := (0:F)) (g.analytic.comp_of_eq hv hv₀) ho
  let p := fun z => (w z).1
  let t := fun z => (w z).2
  have hp : AnalyticAt ℝ p a := analyticAt_fst.comp hw
  have hp₀ : p a = 0 := congrArg Prod.fst hw₀
  have ht : AnalyticAt ℝ t a := analyticAt_snd.comp hw
  apply fg_of_remainders (m := m) (pull p hp hp₀) (of t ht) hg
  intro f _
  obtain ⟨d,u,hd,hu,hf⟩ := hm _ (f.analytic.comp_of_eq hv hv₀)
  have hu' := hu.comp_of_eq hw hw₀
  let c := fun i y => d y i
  have hc (i) : AnalyticAt ℝ (c i) 0 := analyticAt_pi_iff.mp hd i
  let b := fun (i : Fin m) z => c i (p z) * t z ^ i.val
  have hb (i) : AnalyticAt ℝ (b i) a := ((hc i).comp_of_eq hp hp₀).mul (ht.fun_pow _)
  let r := fun z => ∑ i, b i z
  have hr : AnalyticAt ℝ r a := Finset.univ.analyticAt_fun_sum fun i _ => hb i
  have heq : f.rep =ᶠ[𝓝 a] (g.rep * (u ∘ w)) + r := by
    have hw' : Tendsto w (𝓝 a) (𝓝 0) := hw₀ ▸ hw.continuousAt.tendsto
    filter_upwards [hw'.eventually hf] with z hz
    simpa only [comp_apply,he,Pi.add_apply,Pi.mul_apply,r,b,c,p,t,Weierstrass.tailPoly] using hz
  have heq' := (of_eq f.analytic ((g.analytic.mul hu').add hr)).mpr heq
  rw [of_add (g.analytic.mul hu') hr,of_mul g.analytic hu',of_rep g,of_rep f] at heq'
  refine ⟨of _ hu',fun i => of _ (hc i),heq'.trans ?_⟩
  have hrem : of r hr = remainder (pull p hp hp₀) (of t ht) (fun i => of _ (hc i)) := by
    rw [show of r hr = ∑ i, of _ (hb i) from of_sum Finset.univ hb]
    apply Finset.sum_congr rfl
    intro i _
    rw [pull_of hp hp₀ (hc i),← of_pow ht i.val]
    rfl
  rw [hrem]

private theorem fg_of_nonzero [FiniteDimensional ℝ F] {I : Ideal (RealGerm a)} {g : RealGerm a} (hg : g ∈ I) (hn : g ≠ 0)
    [IsNoetherianRing (RealGerm (0 : F))] (e : (F × ℝ) ≃L[ℝ] E) : I.FG := by
  let v := fun z => a + e z
  let w := fun z => e.symm (z-a)
  have hv : AnalyticAt ℝ v 0 := analyticAt_const.add (e.toContinuousLinearMap.analyticAt _)
  have hw : AnalyticAt ℝ w a := (e.symm.toContinuousLinearMap.analyticAt _).comp
    (analyticAt_id.sub analyticAt_const)
  have hv₀ : v 0 = a := by simp [v]
  have hw₀ : w a = 0 := by simp [w]
  have he (z) : v (w z) = z := by simp [v,w]
  have ho : ¬ (g.rep ∘ v) =ᶠ[𝓝 0] 0 := by
    intro h
    apply hn
    rw [← of_rep g,of_eq_zero]
    filter_upwards [(show Tendsto w (𝓝 a) (𝓝 0) from hw₀ ▸ hw.continuousAt.tendsto).eventually h]
      with z hz
    simpa only [comp_apply,he,Pi.zero_apply] using hz
  obtain ⟨s,hs⟩ := WeierstrassCoordinates.vertical_germ (g.analytic.comp_of_eq hv hv₀) ho
  refine fg_coordinates (v := v ∘ s) (w := s.symm ∘ w) hg
    (hv.comp_of_eq (s.toContinuousLinearMap.analyticAt _) s.map_zero) (by simp [hv₀])
    ((s.symm.toContinuousLinearMap.analyticAt _).comp hw) (by simp [hw₀]) ?_ hs
  exact fun z => by simp [he]

theorem real_noetherian [FiniteDimensional ℝ E] (a : E) : IsNoetherianRing (RealGerm a) := by
  generalize hn : Module.finrank ℝ E = n
  induction n generalizing E with
  | zero =>
    have : Subsingleton E := Module.finrank_zero_iff.mp hn
    apply isNoetherianRing_of_surjective ℝ (RealGerm a) (constant a)
    intro g
    refine ⟨g.rep a,?_⟩
    have he : (fun _ : E => g.rep a) =ᶠ[𝓝 a] g.rep :=
      Eventually.of_forall fun z => congrArg g.rep (Subsingleton.elim a z)
    exact ((of_eq analyticAt_const g.analytic).mpr he).trans (of_rep g)
  | succ n ih =>
    let F := Fin n → ℝ
    have : IsNoetherianRing (RealGerm (0 : F)) := ih _ (by simp [F])
    let e : (F × ℝ) ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq (by
      rw [Module.finrank_prod,hn]
      simp [F])
    apply (isNoetherianRing_iff_ideal_fg _).mpr
    intro I
    by_cases h : ∃ g ∈ I, g ≠ 0
    · obtain ⟨g,hg,hn⟩ := h
      exact fg_of_nonzero hg hn e
    push Not at h
    have he : I = ⊥ := bot_unique fun g hg => h g hg
    rw [he]
    exact Submodule.fg_bot

end Hilbert16.Flags.AnalyticGerm
