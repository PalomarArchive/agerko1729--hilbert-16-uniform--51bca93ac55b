module

public import Hilbert16.Elimination.Contact

@[expose] public section

/-!
# Centres of independent equations

The hypotheses concern an input filter and an independent state
neighbourhood. They imply the Taylor estimates on every segment
to the derivative centre, even with a moving input and state.
-/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination
variable {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {ι : Type*} {l : Filter P} {s : Filter ι} {f : P × ℝ → ℝ}
  {t : ℝ} {m : ℕ} {p : ι → P} {z y v : ι → ℝ}

theorem between_tendsto (hz : Tendsto z s (𝓝 t)) (hy : Tendsto y s (𝓝 t))
    (hv : ∀ᶠ i in s, v i ∈ uIcc (z i) (y i)) : Tendsto v s (𝓝 t) := by
  have h₁ := hz.min hy
  have h₂ := hz.max hy
  rw [min_self] at h₁
  rw [max_self] at h₂
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂
    (hv.mono fun _ hi => hi.1) (hv.mono fun _ hi => hi.2)

theorem analytic_segment (ha : ∀ᶠ q in l ×ˢ 𝓝 t, AnalyticAt ℝ f q)
    (hp : Tendsto p s l) (hz : Tendsto z s (𝓝 t)) (hy : Tendsto y s (𝓝 t)) :
    ∀ᶠ i in s, AnalyticOnNhd ℝ (fun w => f (p i,w)) (uIcc (z i) (y i)) := by
  obtain ⟨U,hU,V,hV,h⟩ := mem_prod_iff.mp ha
  obtain ⟨a,b,ht,hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  have he := Ioo_mem_nhds ht.1 ht.2
  filter_upwards [hp.eventually hU,hz.eventually he,hy.eventually he] with i hi hz hy w hw
  have h₁ : w ∈ Ioo a b := ⟨(lt_min hz.1 hy.1).trans_le hw.1,hw.2.trans_lt (max_lt hz.2 hy.2)⟩
  have h₂ : AnalyticAt ℝ f (p i,w) := h ⟨hi,hab h₁⟩
  exact h₂.comp (analyticAt_const.prod analyticAt_id)

/-- A regular chart obtained from a nonzero directional jet. -/
structure Contact (l : Filter P) (f : P × ℝ → ℝ) (t : ℝ) (m : ℕ) where
  chart : Coordinate l (vertical f (m-1)) t
  order : 2 ≤ m
  analytic : ∀ᶠ q in l ×ˢ 𝓝 t, AnalyticAt ℝ f q
  g : ℝ
  nonzero : g ≠ 0
  top : Tendsto (vertical f m) (l ×ˢ 𝓝 t) (𝓝 g)
  low : ∀ j < m, Tendsto (vertical f j) (l ×ˢ 𝓝 t) (𝓝 0)

theorem exists_contact (hm : 2 ≤ m) {g : ℝ} (hg : g ≠ 0)
    (ha : ∀ᶠ q in l ×ˢ 𝓝 t, AnalyticAt ℝ f q)
    (ht : Tendsto (vertical f m) (l ×ˢ 𝓝 t) (𝓝 g))
    (hl : ∀ j < m, Tendsto (vertical f j) (l ×ˢ 𝓝 t) (𝓝 0)) :
    Nonempty (Contact l f t m) := by
  obtain ⟨C⟩ := contact (by omega) hg ha ht (hl (m-1) (by omega))
  exact ⟨⟨C,hm,ha,g,hg,ht,hl⟩⟩

namespace Contact
variable (C : Contact l f t m)

def base (p : P) := C.chart.box.root (p,0)

def coeff (p : P) (j : ℕ) := vertical f j (p,C.base p)

def H (p : P) := mass m (C.coeff p)

theorem base_limit : Tendsto C.base l (𝓝 t) :=
  C.chart.limit.comp (tendsto_id.prodMk tendsto_const_nhds)

theorem coeff_limit {j : ℕ} (hj : j < m) :
    Tendsto (fun p => C.coeff p j) l (𝓝 0) :=
  (C.low _ hj).comp (tendsto_id.prodMk C.base_limit)

theorem mass_limit : Tendsto C.H l (𝓝 0) := by
  have he : mass m (fun _ => 0) = 0 := by
    unfold mass
    refine Finset.sum_eq_zero fun i hi => ?_
    simp [ne_of_gt (power_pos (m := m) (j := i) (by have := Finset.mem_range.mp hi; omega))]
  rw [← he]
  exact mass_tendsto fun j hj => C.coeff_limit (by omega)

def along (hp : Tendsto p s l) (hy : Tendsto y s (𝓝 t)) : Centre s m where
  hm := C.order
  f := fun i w => f (p i,w)
  z := C.base ∘ p
  y := y
  analytic := analytic_segment C.analytic hp (C.base_limit.comp hp) hy
  centre := ((hp.prodMk tendsto_const_nhds).eventually C.chart.large).mono
    fun _ hi => C.chart.apply_restore hi
  g := C.g
  hg := C.nonzero
  uniform := fun _ hv => C.top.comp (hp.prodMk (between_tendsto (C.base_limit.comp hp) hy hv))

end Contact
end Hilbert16.Elimination
