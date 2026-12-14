module

public import Hilbert16.Flags.Chart
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-!
# The coefficient algebra of a flag chart

Only the logged nodes and their reciprocals are needed. Forward
substitution proves closure under original-coordinate derivatives.
Back substitution proves closure after pulling the algebra back to
the independent flag coordinates.
-/

open Filter Function Set
open scoped Topology Classical

noncomputable section

namespace Hilbert16.Flags.Frame

variable {α Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  (g : Frame α) {x z : α → ℝ}

def coeffs := Algebra.adjoin ℝ ((↑g.dependent : Set (α → ℝ)) ∪ Inv.inv '' ↑g.dependent)

theorem coeff_of_dep (hz : z ∈ g.dependent) : z ∈ g.coeffs := Algebra.subset_adjoin (.inl hz)
theorem coeff_inv (hz : z ∈ g.dependent) : z⁻¹ ∈ g.coeffs :=
  Algebra.subset_adjoin (.inr ⟨z,hz,rfl⟩)

theorem coeff_const (r : ℝ) : (fun _ => r) ∈ g.coeffs := g.coeffs.algebraMap_mem r

def slopes (π : Y → α) (U : Set Y) (v : Y) : Submodule ℝ (α → ℝ) where
  carrier := {z | ∃ c ∈ g.coeffs, ∀ y ∈ U, AnalyticAt ℝ (z ∘ π) y ∧ fderiv ℝ (z ∘ π) y v = c (π y)}
  zero_mem' := ⟨0,g.coeffs.zero_mem,fun _ _ => ⟨analyticAt_const,by simp⟩⟩
  add_mem' := by
    rintro x z ⟨c,hc,hx⟩ ⟨d,hd,hz⟩
    refine ⟨c+d,g.coeffs.add_mem hc hd,fun y hy => ?_⟩
    obtain ⟨hx,hx'⟩ := hx y hy
    obtain ⟨hz,hz'⟩ := hz y hy
    refine ⟨hx.add hz,?_⟩
    change fderiv ℝ (x ∘ π + z ∘ π) y v = _
    rw [fderiv_add hx.differentiableAt hz.differentiableAt,add_apply,hx',hz']
    rfl
  smul_mem' := by
    rintro r z ⟨c,hc,hz⟩
    refine ⟨r • c,g.coeffs.smul_mem hc r,fun y hy => ?_⟩
    obtain ⟨hz,hz'⟩ := hz y hy
    refine ⟨hz.const_smul,?_⟩
    change fderiv ℝ (r • (z ∘ π)) y v = _
    rw [fderiv_const_smul hz.differentiableAt,smul_apply,hz']
    rfl

variable {g} {π : Y → α} {U : Set Y} {v : Y}

theorem slopes_const (r : ℝ) : (fun _ => r) ∈ g.slopes π U v :=
  ⟨0,g.coeffs.zero_mem,fun _ _ => ⟨analyticAt_const,by simp [comp_def]⟩⟩

theorem slopes_mul (hx : x ∈ g.coeffs) (hz : z ∈ g.coeffs)
    (hs : x ∈ g.slopes π U v) (ht : z ∈ g.slopes π U v) : x*z ∈ g.slopes π U v := by
  obtain ⟨c,hc,hs⟩ := hs
  obtain ⟨d,hd,ht⟩ := ht
  refine ⟨x*d+z*c,g.coeffs.add_mem (g.coeffs.mul_mem hx hd) (g.coeffs.mul_mem hz hc),fun y hy => ?_⟩
  obtain ⟨hs,hs'⟩ := hs y hy
  obtain ⟨ht,ht'⟩ := ht y hy
  refine ⟨hs.mul ht,?_⟩
  change fderiv ℝ ((x ∘ π) * (z ∘ π)) y v = _
  rw [fderiv_mul hs.differentiableAt ht.differentiableAt,add_apply,smul_apply,smul_apply,hs',ht']
  rfl

theorem slopes_inv (hz : z ∈ g.dependent) (hp : ∀ y ∈ U, 0 < z (π y))
    (hs : z ∈ g.slopes π U v) : z⁻¹ ∈ g.slopes π U v := by
  obtain ⟨c,hc,hs⟩ := hs
  refine ⟨-(z⁻¹^2)*c,g.coeffs.mul_mem (g.coeffs.neg_mem (g.coeffs.pow_mem (g.coeff_inv hz) _)) hc,
    fun y hy => ?_⟩
  have hn : (z ∘ π) y ≠ 0 := (hp y hy).ne'
  obtain ⟨hs,hs'⟩ := hs y hy
  refine ⟨hs.inv hn,?_⟩
  have hd := ((hasDerivAt_inv hn).comp_hasFDerivAt y hs.differentiableAt.hasFDerivAt).fderiv
  change fderiv ℝ (Inv.inv ∘ (z ∘ π)) y v = _
  rw [hd,smul_apply,hs']
  simp only [smul_eq_mul,comp_apply,Pi.mul_apply,Pi.neg_apply,Pi.pow_apply,Pi.inv_apply,inv_pow]

theorem slopes_algebra (hp : ∀ z ∈ g.dependent, ∀ y ∈ U, 0 < z (π y))
    (hs : ∀ z ∈ g.dependent, z ∈ g.slopes π U v) (hx : x ∈ g.coeffs) :
    x ∈ g.slopes π U v := by
  induction hx using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with hz | ⟨t,ht,rfl⟩
    · exact hs z hz
    exact slopes_inv ht (hp t ht) (hs t ht)
  | algebraMap r => exact slopes_const r
  | add x y _ _ h k => exact (g.slopes π U v).add_mem h k
  | mul x y hx hy h k => exact slopes_mul hx hy h k

variable {ι : Type*} [Fintype ι] {l : Filter (ι → ℝ)} {f g : Frame (ι → ℝ)}
  {z : (ι → ℝ) → ℝ}

theorem Reaches.original_slopes (h : Reaches l f g) (hf : f.Initial) (v : ι → ℝ) :
    ∀ z ∈ g.nodes, z ∈ g.slopes id g.domain v := by
  refine h.forward_substitute _ (fun z hz => ?_) (fun z hz hs => ?_)
  · obtain ⟨d,rfl⟩ := hf.linear hz
    refine ⟨fun _ => d v,g.coeff_const _,fun x _ => ⟨d.analyticAt _,?_⟩⟩
    simp
  obtain ⟨c,hc,hs⟩ := hs
  refine ⟨z⁻¹*c,g.coeffs.mul_mem (g.coeff_inv hz) hc,fun x hx => ?_⟩
  have hp := hx z hz
  obtain ⟨ha,hd⟩ := hs x hx
  simp only [comp_id,id_eq] at ha hd ⊢
  have he : fderiv ℝ (log z) x = (z x)⁻¹ • fderiv ℝ z x :=
    (ha.differentiableAt.hasFDerivAt.log hp.ne').fderiv
  refine ⟨(analyticAt_log hp).comp ha,?_⟩
  rw [he,smul_apply,hd]
  rfl

theorem Reaches.original_coeffs (h : Reaches l f g) (hf : f.Initial)
    (v : ι → ℝ) (hz : z ∈ g.coeffs) : z ∈ g.slopes id g.domain v :=
  slopes_algebra (fun z hz _ hx => hx z hz)
    (fun z hz => h.original_slopes hf v z (Finset.mem_union_left _ (h.valid.dep hz))) hz

variable [l.NeBot] {π : g.Space → ι → ℝ} {U : Set g.Space}

omit [Fintype ι] in
theorem Valid.chart_slopes (h : g.Valid l) (ho : IsOpen U) (hp : MapsTo π U g.domain)
    (hi : ∀ y ∈ U, g.chart (π y) = y) (v : g.Space) :
    ∀ z ∈ g.nodes, z ∈ g.slopes π U v := by
  have he : Submodule.span ℝ (↑g.nodes : Set ((ι → ℝ) → ℝ)) ≤ g.slopes π U v := by
    refine h.back_substitute _ (slopes_const 1) (fun z hz => ?_) (fun z hz hs => ?_)
    · let i : ↥g.coords := ⟨z,hz⟩
      let d : g.Space →L[ℝ] ℝ := ContinuousLinearMap.proj i
      refine ⟨fun _ => v i,g.coeff_const _,fun y hy => ?_⟩
      have he : z ∘ π =ᶠ[𝓝 y] d := by
        filter_upwards [ho.mem_nhds hy] with a ha
        exact congrFun (hi a ha) i
      exact ⟨(d.analyticAt _).congr he.symm,by rw [he.fderiv_eq,d.fderiv]; rfl⟩
    obtain ⟨c,hc,hs⟩ := hs
    refine ⟨z*c,g.coeffs.mul_mem (g.coeff_of_dep hz) hc,fun y hy => ?_⟩
    obtain ⟨ha,hd⟩ := hs y hy
    have he : (fun a => Real.exp ((log z ∘ π) a)) =ᶠ[𝓝 y] z ∘ π := by
      filter_upwards [ho.mem_nhds hy] with a ha
      exact Real.exp_log (hp ha z hz)
    refine ⟨ha.rexp.congr he,?_⟩
    have hh := ha.differentiableAt.hasFDerivAt.exp.fderiv
    rw [← he.fderiv_eq,hh,smul_apply,hd]
    change Real.exp (Real.log (z (π y))) * c (π y) = _
    rw [Real.exp_log (hp hy z hz)]
    rfl
  exact fun _ hz => he (Submodule.subset_span hz)

omit [Fintype ι] in
theorem Valid.chart_coeffs (h : g.Valid l) (ho : IsOpen U) (hp : MapsTo π U g.domain)
    (hi : ∀ y ∈ U, g.chart (π y) = y) (v : g.Space) (hz : z ∈ g.coeffs) :
    z ∈ g.slopes π U v :=
  slopes_algebra (fun z hz _ hy => hp hy z hz)
    (fun z hz => h.chart_slopes ho hp hi v z (Finset.mem_union_left _ (h.dep hz))) hz

end Hilbert16.Flags.Frame
