module

public import Hilbert16.Flags.Coefficients

@[expose] public section

/-!
# Recovering derivatives in the independent inputs

An ordered list of directional differentiations suffices for
every coordinate multi-index. The resulting operator belongs to
the linear span of coordinate derivatives of at most the same
order, multiplied by elements of the flag coefficient algebra.
-/

open Filter Function Set
open scoped Topology Classical

noncomputable section

namespace Hilbert16.Flags.Frame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def partials : List E → (E → ℝ) → E → ℝ
  | [], f => f
  | v::vs, f => fun x => fderiv ℝ (partials vs f) x v

theorem partials_smooth (vs : List E) {f : E → ℝ} {x : E} {m : ℕ}
    (hf : ContDiffAt ℝ (vs.length + m : ℕ) f x) : ContDiffAt ℝ m (partials vs f) x := by
  induction vs generalizing m with
  | nil => simpa [partials] using hf
  | cons v vs ih =>
    have he : (v::vs).length + m = vs.length + (m+1) := by simp; omega
    rw [he] at hf
    have hd := ih (m := m+1) hf
    exact (hd.fderiv_right (by simp)).clm_apply contDiffAt_const

variable {ι : Type*} [Fintype ι] {l : Filter (ι → ℝ)} {f : Frame (ι → ℝ)}
  (g : Frame (ι → ℝ))

def axis (i : ↥g.coords) : g.Space := Pi.single i 1

abbrev Operator := (g.Space → ℝ) → (ι → ℝ) → ℝ

def term (c : (ι → ℝ) → ℝ) (js : List ↥g.coords) : g.Operator :=
  fun F x => c x * partials (js.map g.axis) F (g.chart x)

/-- Finite linear combinations, with coefficients independent of the input function. -/
def expressions (m : ℕ) : Submodule ℝ g.Operator :=
  Submodule.span ℝ {T | ∃ c ∈ g.coeffs, ∃ js : List ↥g.coords, js.length ≤ m ∧ T = g.term c js}

omit [Fintype ι] in
theorem term_mem {c} (hc : c ∈ g.coeffs) {js : List ↥g.coords} {m : ℕ} (hm : js.length ≤ m) :
    g.term c js ∈ g.expressions m :=
  Submodule.subset_span ⟨c,hc,js,hm,rfl⟩

variable {g}

omit [Fintype ι] in
theorem axis_sum (z : g.Space) : (∑ j, z j • g.axis j) = z := by
  ext i
  simp [axis,Pi.single_apply,mul_ite]

theorem Reaches.chart_directions (h : Reaches l f g) (hf : f.Initial) (v : ι → ℝ) :
    ∃ c : ↥g.coords → (ι → ℝ) → ℝ, (∀ j, c j ∈ g.coeffs) ∧
      ∀ x ∈ g.domain, fderiv ℝ g.chart x v = ∑ j, c j x • g.axis j := by
  have hs (j : ↥g.coords) := h.original_slopes hf v j.val (g.coords_subset_nodes j.property)
  choose c hc he using hs
  refine ⟨c,hc,fun x hx => ?_⟩
  have hp := (h.chart_analytic hf x hx).differentiableAt
  have hh (j : ↥g.coords) : fderiv ℝ g.chart x v j = c j x := by
    have hi := DFunLike.congr_fun (fderiv_apply hp j) v
    exact hi.symm.trans (he j x hx).2
  simp_rw [← hh]
  exact (axis_sum _).symm

theorem Reaches.step_term (h : Reaches l f g) (hf : f.Initial) (v : ι → ℝ)
    {c} (hc : c ∈ g.coeffs) {js : List ↥g.coords} {m : ℕ} (hm : js.length ≤ m) :
    ∃ T ∈ g.expressions (m+1), ∀ x ∈ g.domain, ∀ F, ContDiffAt ℝ (m+1 : ℕ) F (g.chart x) →
      DifferentiableAt ℝ (g.term c js F) x ∧ fderiv ℝ (g.term c js F) x v = T F x := by
  obtain ⟨d,hd,hd'⟩ := h.original_coeffs hf v hc
  obtain ⟨b,hb,hb'⟩ := h.chart_directions hf v
  let T := g.term d js + ∑ j, g.term (c*b j) (j::js)
  have ht : T ∈ g.expressions (m+1) :=
    (g.expressions _).add_mem (g.term_mem hd (by omega))
      ((g.expressions _).sum_mem (fun j _ => g.term_mem (g.coeffs.mul_mem hc (hb j)) (by simp [hm])))
  refine ⟨T,ht,fun x hx F hF => ?_⟩
  have hq := (h.chart_analytic hf x hx).differentiableAt
  obtain ⟨hc,heqc⟩ := hd' x hx
  simp only [comp_id,id_eq] at hc heqc
  let G := partials (js.map g.axis) F
  have hs : ContDiffAt ℝ 1 G (g.chart x) := partials_smooth (m := 1) (js.map g.axis)
    (hF.of_le (by exact_mod_cast show (js.map g.axis).length+1 ≤ m+1 by simpa using hm))
  have hs := hs.differentiableAt one_ne_zero
  have hz := hs.comp x hq
  refine ⟨hc.differentiableAt.mul hz,?_⟩
  change fderiv ℝ (c * (G ∘ g.chart)) x v = _
  rw [fderiv_mul hc.differentiableAt hz,fderiv_comp x hs hq,add_apply,smul_apply,smul_apply,
    ContinuousLinearMap.comp_apply,heqc,hb' x hx,map_sum]
  simp only [map_smul,T,Pi.add_apply,Pi.mul_apply,Finset.sum_apply,term,List.map_cons,
    partials,smul_eq_mul,comp_apply,Finset.mul_sum,G,mul_assoc]
  ring

theorem Reaches.step_expression (h : Reaches l f g) (hf : f.Initial) (v : ι → ℝ)
    {m : ℕ} {S : g.Operator} (hs : S ∈ g.expressions m) :
    ∃ T ∈ g.expressions (m+1), ∀ x ∈ g.domain, ∀ F, ContDiffAt ℝ (m+1 : ℕ) F (g.chart x) →
      DifferentiableAt ℝ (S F) x ∧ fderiv ℝ (S F) x v = T F x := by
  induction hs using Submodule.span_induction with
  | mem S hs =>
    obtain ⟨c,hc,js,hm,rfl⟩ := hs
    exact h.step_term hf v hc hm
  | zero => exact ⟨0,(g.expressions _).zero_mem,fun _ _ _ _ => ⟨differentiableAt_const _,by simp⟩⟩
  | add S T _ _ hs ht =>
    obtain ⟨S',hs,he⟩ := hs
    obtain ⟨T',ht,hf⟩ := ht
    refine ⟨S'+T',(g.expressions _).add_mem hs ht,fun x hx F hF => ?_⟩
    obtain ⟨hd,he⟩ := he x hx F hF
    obtain ⟨hd',he'⟩ := hf x hx F hF
    refine ⟨hd.add hd',?_⟩
    simp only [Pi.add_apply,fderiv_add hd hd',add_apply,he,he']
  | smul c S _ hs =>
    obtain ⟨S',hs,he⟩ := hs
    refine ⟨c • S',(g.expressions _).smul_mem c hs,fun x hx F hF => ?_⟩
    obtain ⟨hd,he⟩ := he x hx F hF
    refine ⟨hd.const_smul c,?_⟩
    simp only [Pi.smul_apply,fderiv_const_smul hd,smul_apply,he]

/-- The recovery formula of Lemma 4.10, on the whole open chart domain. -/
theorem Reaches.recover (h : Reaches l f g) (hf : f.Initial) (vs : List (ι → ℝ)) :
    ∃ T ∈ g.expressions vs.length, ∀ x ∈ g.domain, ∀ F, ContDiffAt ℝ vs.length F (g.chart x) →
      partials vs (F ∘ g.chart) x = T F x := by
  induction vs with
  | nil =>
    exact ⟨g.term 1 [],g.term_mem g.coeffs.one_mem le_rfl,fun _ _ _ _ => by simp [term,partials]⟩
  | cons v vs ih =>
    obtain ⟨S,hs,he⟩ := ih
    obtain ⟨T,ht,he'⟩ := h.step_expression hf v hs
    refine ⟨T,ht,fun x hx F hF => ?_⟩
    have hi : ContDiffAt ℝ vs.length F (g.chart x) := hF.of_le (by simp)
    have hd := (h.chart_analytic hf x hx).continuousAt.eventually (hi.eventually (by simp))
    have heq : partials vs (F ∘ g.chart) =ᶠ[𝓝 x] S F := by
      filter_upwards [(h.open_domain hf).mem_nhds hx,hd] with a ha hd
      exact he _ ha _ hd
    change fderiv ℝ (partials vs (F ∘ g.chart)) x v = _
    rw [heq.fderiv_eq]
    exact (he' x hx F hF).2

omit [Fintype ι] in
theorem Valid.chart_partials [l.NeBot] (h : g.Valid l) {π : g.Space → ι → ℝ} {U : Set g.Space}
    (ho : IsOpen U) (hp : MapsTo π U g.domain) (hi : ∀ y ∈ U, g.chart (π y) = y)
    {c} (hc : c ∈ g.coeffs) (vs : List g.Space) :
    ∃ d ∈ g.coeffs, ∀ y ∈ U, partials vs (c ∘ π) y = d (π y) := by
  induction vs with
  | nil => exact ⟨c,hc,fun _ _ => rfl⟩
  | cons v vs ih =>
    obtain ⟨d,hd,he⟩ := ih
    obtain ⟨e,he',hh⟩ := h.chart_coeffs ho hp hi v hd
    refine ⟨e,he',fun y hy => ?_⟩
    have heq : partials vs (c ∘ π) =ᶠ[𝓝 y] d ∘ π :=
      Eventually.mono (ho.mem_nhds hy) fun _ h => he _ h
    change fderiv ℝ (partials vs (c ∘ π)) y v = _
    rw [heq.fderiv_eq]
    exact (hh y hy).2

end Hilbert16.Flags.Frame
