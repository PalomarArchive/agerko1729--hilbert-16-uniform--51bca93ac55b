module

public import Hilbert16.Flags.ContactQuotient

@[expose] public section

/-! If two ordinary arcs agree through the preceding
order, the difference of composed jets at the next
order is given by the ordinary Jacobian alone. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.DiscEstimate
variable {ι : Type} [Fintype ι] {k : ℕ} {a : ℂ}
  {u v : ℂ → ι → ℂ} {H : ℂ × (ι → ℂ) → ℂ}

lemma project_jet (hu : AnalyticAt ℂ u a) (i : ι) (k : ℕ) :
    iteratedDeriv k (fun t => u t i) a = iteratedDeriv k u a i := by
  let p : (ι → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
  change iteratedDeriv k (p ∘ u) a = _
  rw [iteratedDeriv_eq_iteratedFDeriv,p.iteratedFDeriv_comp_left (hu.contDiffAt (n := k)) le_rfl]
  rfl

lemma jet_quotient (hu : AnalyticAt ℂ u a) (hv : AnalyticAt ℂ v a)
    (hh : ∀ j < k,iteratedDeriv j u a = iteratedDeriv j v a) :
    Tendsto (fun z => ((z-a)^k)⁻¹ • (u z-v z)) (𝓝[≠] a)
      (𝓝 ((k.factorial:ℂ)⁻¹ • (iteratedDeriv k u a-iteratedDeriv k v a))) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  let p : (ι → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
  have h₁ : AnalyticAt ℂ (fun z => u z i) a := (p.analyticAt _).comp hu
  have h₂ : AnalyticAt ℂ (fun z => v z i) a := (p.analyticAt _).comp hv
  have ht (j : ℕ) : iteratedDeriv j ((fun z => u z i)-(fun z => v z i)) a =
      iteratedDeriv j u a i - iteratedDeriv j v a i := by
    rw [iteratedDeriv_sub h₁.contDiffAt h₂.contDiffAt,project_jet hu,project_jet hv]
  have he := contact_quotient (k := k) (h₁.sub h₂) (fun j hj => by rw [ht,hh _ hj,sub_self])
  simpa only [ht,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,div_eq_inv_mul] using he

theorem arc_contact (hu : AnalyticAt ℂ u a) (hv : AnalyticAt ℂ v a) (hH : AnalyticAt ℂ H (a,v a))
    (hk : 0 < k) (hh : ∀ j < k,iteratedDeriv j u a = iteratedDeriv j v a) :
    iteratedDeriv k (fun z => H (z,u z)) a - iteratedDeriv k (fun z => H (z,v z)) a =
      fderiv ℂ H (a,v a) (0,iteratedDeriv k u a-iteratedDeriv k v a) := by
  have ha : u a = v a := by simpa using hh 0 hk
  let s := fun z => ((z-a)^k)⁻¹
  let b := (k.factorial:ℂ)⁻¹
  let d := iteratedDeriv k u a-iteratedDeriv k v a
  have hd := jet_quotient hu hv hh
  have ht : Tendsto (fun z => s z • ((z,u z)-(z,v z))) (𝓝[≠] a) (𝓝 (b • ((0:ℂ),d))) := by
    have hp := (tendsto_const_nhds (x := (0:ℂ))).prodMk_nhds hd
    simpa only [s,b,d,Prod.mk_sub_mk,sub_self,Prod.smul_mk,smul_zero] using hp
  have hf : AnalyticAt ℂ (fun z => (z,u z)) a := analyticAt_id.prod hu
  have hg : AnalyticAt ℂ (fun z => (z,v z)) a := analyticAt_id.prod hv
  have hn : Tendsto (fun z => (z,u z)) (𝓝[≠] a) (𝓝 (a,v a)) := by
    rw [← ha];exact hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have he := strict_division hH.hasStrictFDerivAt hn (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ht
  let F := fun z => H (z,u z)
  let G := fun z => H (z,v z)
  have hF : AnalyticAt ℂ F a := hH.comp_of_eq hf (by simp [ha])
  have hG : AnalyticAt ℂ G a := hH.comp_of_eq hg rfl
  have ht : Tendsto (fun z => (F-G) z/(z-a)^k) (𝓝[≠] a)
      (𝓝 (fderiv ℂ H (a,v a) (0,d)/(k.factorial:ℂ))) := by
    simpa only [Pi.sub_apply,F,G,div_eq_inv_mul,s,b,map_smul,smul_eq_mul] using he
  have hp := (quotient_contact (hF.sub hG) ht).2
  rw [iteratedDeriv_sub hF.contDiffAt hG.contDiffAt] at hp
  exact (div_left_inj' (by exact_mod_cast Nat.factorial_ne_zero k)).mp hp

end Hilbert16.Flags.DiscEstimate

