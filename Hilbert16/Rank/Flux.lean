module

public import Hilbert16.Rotation.Variation

@[expose] public section

/-!
# Section multipliers on a periodic orbit

Split the primitive of the divergence into its linear drift and
a periodic potential. The potential is single-valued on the orbit.
The resulting weighted area formula works for every positive-time
passage along the orbit, in arbitrary transverse coordinates.
-/

open Dulac Set Filter Function
open scoped Topology

namespace Hilbert16.Holonomy

noncomputable section

variable {X : Plane → Plane} {C : Set Plane}

def divg (X : Plane → Plane) (z : Plane) := Rotation.trace (fderiv ℝ X z)

structure Density (X : Plane → Plane) (C : Set Plane) where
  mean : ℝ
  potential : Plane → ℝ
  γ : ℝ → Plane
  ode : ∀ t, HasDerivAt γ (X (γ t)) t
  covers : range γ = C
  law : ∀ t, HasDerivAt (fun s => potential (γ s)) (divg X (γ t) - mean) t

theorem density (ha : AnalyticOnNhd ℝ X univ) (hp : IsPeriodicOrbit X C) : Nonempty (Density X C) := by
  obtain ⟨γ,hγ,hper,hn,he⟩ := hp
  have hγ' := continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
  obtain ⟨T,hT,hp⟩ := periods_eq_zmultiples hγ' hn hper
  have hper' : Periodic γ T := show T ∈ periods γ from hp.symm ▸ AddSubgroup.mem_zmultiples T
  let a := fun t => divg X (γ t)
  have hc : Continuous a := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hd := (ha _ (mem_univ (γ t))).fderiv.continuousAt.comp (hγ t).continuousAt
    exact (hd.clm_apply continuousAt_const).fst.add (hd.clm_apply continuousAt_const).snd
  let z := fun t => ∫ s in 0..t, a s
  have hz (t) : HasDerivAt z (a t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  let m := z T / T
  let b := fun t => z t - m*t
  have hb (t) : HasDerivAt b (a t - m) t := by
    exact ((hz t).sub ((hasDerivAt_id' t).const_mul m)).congr_deriv (by rw [mul_one])
  have hpb : Periodic b T := by
    let u := fun t => b (t+T) - b t
    have hu (t) : HasDerivAt u 0 t := by
      refine (((hb (t+T)).comp t ((hasDerivAt_id' t).add_const T)).sub (hb t)).congr_deriv ?_
      simp [a,hper' t]
    intro t
    have h := is_const_of_deriv_eq_zero (fun s => (hu s).differentiableAt) (fun s => (hu s).deriv) t 0
    have h₀ : u 0 = 0 := by simp [u,b,m,div_mul_cancel₀ _ hT.ne',z]
    exact sub_eq_zero.mp (h.trans h₀)
  have hd {s t : ℝ} (h : γ s = γ t) : b s = b t := by
    have h' := (solution_eq_iff_period (ha.contDiff (n := 1)).locallyLipschitz hγ s t).mp h
    rw [hp,AddSubgroup.mem_zmultiples_iff] at h'
    obtain ⟨n,hn⟩ := h'
    simpa only [hn,add_sub_cancel] using hpb.zsmul n t
  let f := fun x => b (invFun γ x)
  have hf : (fun t => f (γ t)) = b := funext fun _ => hd apply_invFun_apply
  exact ⟨⟨m,f,γ,hγ,he,fun t => by rw [hf]; exact hb t⟩⟩

namespace Density

variable (D : Density X C) {σ β : ℝ → Plane} {ψ : Plane → Plane}
  {H τ : ℝ → ℝ} {r : ℝ}

def factor (σ : ℝ → Plane) (r : ℝ) :=
  det (X (σ r)) (deriv σ r) * Real.exp (-D.potential (σ r))

theorem factor_ne (h : det (X (σ r)) (deriv σ r) ≠ 0) : D.factor σ r ≠ 0 :=
  mul_ne_zero h (Real.exp_ne_zero _)

/-- Liouville's formula with the oriented section factors retained. -/
theorem flux (ha : AnalyticOnNhd ℝ X univ) (hm : σ r ∈ C)
    (hH : DifferentiableAt ℝ H r) (hβ : DifferentiableAt ℝ β (H r))
    (h : ∀ᶠ s in 𝓝 r, Travels X σ ψ τ s ∧ ψ (s,τ s) = β (H s)) :
    deriv H r * D.factor β (H r) = Real.exp (D.mean*τ r) * D.factor σ r := by
  obtain ⟨c,hc⟩ := D.covers.symm.subset hm
  obtain ⟨hr,he⟩ := h.self_of_nhds
  have h₀ := left_mem_Icc.mpr hr.pos.le
  have h₁ := right_mem_Icc.mpr hr.pos.le
  let γ := fun t => D.γ (t+c)
  have hd (t) : HasDerivAt γ (X (γ t)) t := solution_shift D.ode c t
  have heq (t) (ht : t ∈ Icc 0 (τ r)) : γ t = ψ (r,t) := by
    let F := fun p : ℝ × Plane => X p.2
    have ha' (z) : AnalyticAt ℝ F (0,z) := (ha _ (mem_univ z)).comp_of_eq analyticAt_snd rfl
    exact GermFlow.Solution.unique (F := F) (c := 0)
      (fun s _ => ⟨hd s,ha' _⟩) (fun s hs => ⟨hr.ode s hs,ha' _⟩)
      (by simp [γ,hc,hr.start]) ht
  let A := fun t => D.potential (γ t) + D.mean*t
  have hA (t) : HasDerivAt A (divg X (γ t)) t := by
    refine (((D.law (t+c)).comp t ((hasDerivAt_id' t).add_const c)).add
      ((hasDerivAt_id' t).const_mul D.mean)).congr_deriv ?_
    simp [γ]
  let v := fun t => X (γ t)
  let w := Dulac.Periodic.variation ψ r 1
  let f := fun t => det (v t) (w t) * Real.exp (-A t)
  have hv (t) : HasDerivAt v (fderiv ℝ X (γ t) (v t)) t :=
    (ha _ (mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt t (hd t)
  have hw (t) (ht : t ∈ Ioo 0 (τ r)) : HasDerivAt w (fderiv ℝ X (γ t) (w t)) t := by
    rw [heq _ (Ioo_subset_Icc_self ht)]
    apply Dulac.Periodic.variation_derivative 1 (ha _ (mem_univ _)).differentiableAt
    filter_upwards [h,hr.time.continuousAt (Ioi_mem_nhds ht.2)] with s hs hts
    exact ⟨hs.1.analytic _ ⟨ht.1.le,hts.le⟩,hs.1.ode _ ⟨ht.1.le,hts.le⟩⟩
  have hf (t) (ht : t ∈ Ioo 0 (τ r)) : HasDerivAt f 0 t := by
    refine ((Rotation.det_deriv (hv t) (hw t ht)).mul (hA t).neg.exp).congr_deriv ?_
    rw [Rotation.det_trace]
    unfold divg
    ring
  have hcon : ContinuousOn f (Icc 0 (τ r)) := by
    intro t ht
    have hw' : ContinuousAt w t :=
      (((hr.analytic _ ht).fderiv.continuousAt.comp_of_eq
        (continuousAt_const.prodMk continuousAt_id) rfl).clm_apply continuousAt_const)
    have hv' := (hv t).continuousAt
    exact (((hv'.fst.mul hw'.snd).sub (hv'.snd.mul hw'.fst)).mul
      (hA t).continuousAt.neg.rexp).continuousWithinAt
  have hconst : f (τ r) = f 0 := by
    obtain ⟨t,ht,hh⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hr.pos hcon hf
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hh.symm).resolve_right (by simpa using hr.pos.ne'))
  have hw₀ : w 0 = deriv σ r := by
    have hs := (hr.analytic 0 h₀).differentiableAt.hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_id' r).prodMk (hasDerivAt_const r (0:ℝ)))
    exact (hs.congr_of_eventuallyEq (h.mono fun _ hs => hs.1.start.symm)).deriv.symm
  have hw₁ : w (τ r) + deriv τ r • v (τ r) = deriv H r • deriv β (H r) := by
    let L := fderiv ℝ ψ (r,τ r)
    have hh := (hr.analytic _ h₁).differentiableAt
    have hL : L (0,1) = v (τ r) := by
      rw [show v (τ r) = X (ψ (r,τ r)) from congrArg X (heq _ h₁)]
      exact (Dulac.Periodic.time_derivative hh).unique (hr.ode _ h₁)
    have hl := hh.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_id' r).prodMk hr.time.differentiableAt.hasDerivAt)
    have hEnd : (fun s => ψ (s,τ s)) =ᶠ[𝓝 r] β ∘ H := h.mono fun _ h => h.2
    have he' : L (1,deriv τ r) = deriv H r • deriv β (H r) :=
      hl.unique ((hβ.hasDerivAt.scomp r hH.hasDerivAt).congr_of_eventuallyEq hEnd)
    rw [show ((1,deriv τ r):Plane) = (1,0) + deriv τ r • (0,1) by simp,map_add,map_smul,hL] at he'
    exact he'
  have det₁ : det (v (τ r)) (w (τ r)) = deriv H r * det (v (τ r)) (deriv β (H r)) := by
    have e := congrArg (fun x => det (v (τ r)) x) hw₁
    simp [det] at e ⊢
    linear_combination e
  have hstart := (heq _ h₀).trans hr.start
  have hend := (heq _ h₁).trans he
  unfold f at hconst
  rw [hw₀,det₁] at hconst
  simp only [A,v,hstart,hend,mul_zero,add_zero] at hconst
  rw [neg_add_rev,Real.exp_add,Real.exp_neg] at hconst
  unfold factor
  field_simp at hconst
  linear_combination hconst

end Density
end
end Hilbert16.Holonomy
