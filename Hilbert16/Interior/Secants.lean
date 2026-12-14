module

public import Hilbert16.Interior.ProjectedCuts
public import Hilbert16.Interior.FiniteSamples

@[expose] public section

/-!
# Detecting tangency from pairs of points (§12.34)

Uniform bounds for strict polynomial tests on pairs of nearby
points suffice. No analytic presentation of the derivative is
needed. On finitely many samples first choose a threshold, then
choose a common step size and apply the finite-sample lemma.
-/

noncomputable section
open Dulac Set Filter
open scoped Topology
namespace Hilbert16.Geometry

def secant (V : Plane → Plane) (σ : ℝ → Plane) (I : Set ℝ) (δ r : ℝ) :=
  {t ∈ I | t+r ∈ I ∧ det (V (σ t)) (σ (t+r) - σ t)^2 < δ*r^2}

theorem secant_test (u w : Plane) (δ : ℝ) {r : ℝ} (hr : 0 < r) :
    det u w ^ 2 < δ*r^2 ↔ det u (r⁻¹ • w)^2 < δ := by
  have he : det u (r⁻¹ • w) = det u w / r := by
    unfold det
    change u.1 * (r⁻¹ * w.2) - u.2 * (r⁻¹ * w.1) = _
    rw [div_eq_mul_inv]
    ring
  rw [he,div_pow,div_lt_iff₀ (sq_pos_of_pos hr)]

variable {V : Plane → Plane} {σ v : ℝ → Plane} {I : Set ℝ}

theorem secant_limit (ho : IsOpen I) (hd : ∀ t ∈ I, HasDerivAt σ (v t) t) (t : ℝ) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
      (t ∈ I ∧ det (V (σ t)) (v t) = 0) ↔ t ∈ secant V σ I δ r := by
  by_cases ht : t ∈ I
  swap
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => by simp [secant,ht]
  let f := fun w => det (V (σ t)) w ^ 2
  have hc : Continuous f := by unfold f det; fun_prop
  have hl := hc.continuousAt.tendsto.comp (hd t ht).tendsto_slope_zero_right
  have hi : ∀ᶠ r in 𝓝[>] (0:ℝ), t+r ∈ I := by
    have h : ContinuousAt (fun r : ℝ => t+r) 0 := continuousAt_const.add continuousAt_id
    exact (h.eventually (ho.eventually_mem (by simpa using ht))).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  by_cases he : det (V (σ t)) (v t) = 0
  · filter_upwards [hpos] with δ hδ
    have ht' : f (v t) < δ := by simpa [f,he] using hδ
    filter_upwards [hl (gt_mem_nhds ht'),hi,hpos] with r hv hm hr
    exact iff_of_true ⟨ht,he⟩ ⟨ht,hm,(secant_test _ _ _ hr).mpr hv⟩
  have hp : 0 < f (v t) := sq_pos_of_ne_zero he
  filter_upwards [(eventually_lt_nhds hp).filter_mono nhdsWithin_le_nhds] with δ hδ
  filter_upwards [hl (lt_mem_nhds hδ),hpos] with r hv hr
  exact iff_of_false (fun h => he h.2) (fun h => hv.not_gt ((secant_test _ _ _ hr).mp h.2.2))

abbrev Trial := ↥(Ioo (0:ℝ) 1)

variable {α : Type}

theorem secant_uniform {V : α → Plane → Plane} {σ v : α → ℝ → Plane} {I : α → Set ℝ}
    (ho : ∀ a, IsOpen (I a))
    (hd : ∀ a t, t ∈ I a → HasDerivAt (σ a) (v a t) t)
    (hs : Projection.Uniform (fun z : α × (Trial × Trial) =>
      secant (V z.1) (σ z.1) (I z.1) z.2.1 z.2.2)) :
    Projection.Uniform (fun a => {t ∈ I a | det (V a (σ a t)) (v a t) = 0}) := by
  apply hs.of_samples
  intro a k
  have H : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨δ,hδ,h⟩ := (H.and ((eventually_all_finset k).mpr fun t _ =>
    secant_limit (V := V a) (ho a) (hd a) t)).exists
  obtain ⟨r,hr,h'⟩ := (H.and ((eventually_all_finset k).mpr h)).exists
  exact ⟨(a,⟨δ,hδ⟩,⟨r,hr⟩),h'⟩

theorem secant_cuts {V : α → Plane → Plane} {σ v : α → ℝ → Plane} {I : α → Set ℝ}
    (ho : ∀ a, IsOpen (I a)) (hi : ∀ a, (I a).OrdConnected)
    (hd : ∀ a t, t ∈ I a → HasDerivAt (σ a) (v a t) t)
    (hc : ∀ a, ContinuousOn (v a) (I a))
    (hz : Projection.Uniform (fun a => {t ∈ I a | V a (σ a t) = 0}))
    (hs : Projection.Uniform (fun z : α × (Trial × Trial) =>
      secant (V z.1) (σ z.1) (I z.1) z.2.1 z.2.2)) :
    ∃ n, ∀ a, Nonempty (Pieces (V a) (σ a '' I a) (n+(n+1)) (n+1)) := by
  apply projected_cuts ho hi hd hc hz
  exact secant_uniform ho hd hs

end Hilbert16.Geometry
