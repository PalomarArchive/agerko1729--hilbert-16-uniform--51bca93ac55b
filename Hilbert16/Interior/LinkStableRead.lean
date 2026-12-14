module

public import Hilbert16.Interior.LinkCut
public import Hilbert16.Interior.LinkSteps

@[expose] public section

/-!
# Large damping and arbitrary finite layer length

The radius of the complex model is independent of the limiting
ordinary length. A finite iteration on the given flag absorbs an
arbitrarily large finite length.
-/

noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Relax
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {n : ℕ} (B : Damped Q n) {p : Q} (H : StableLaw B p)
    {N : ℕ} {z : ℕ → Fin N → ℝ} {C : Elimination.Flagged z}
    {q : (Fin N → ℝ) →L[ℝ] Point Q n}

def state (u : ℝ) (x : Point Q n) := solution B.F x u

def Good (r : ℝ) (x : Point Q n) := x ∈ valid B.F ∧ ∀ t ∈ Time, |state B t x| ≤ r

theorem begin_step {r : ℝ} (h : ∀ᶠ u in near C (Point Q n), Good B r (arg C q u)) :
    Step C q (state B 0) := by
  let v := ContinuousLinearMap.snd ℝ (V Q n) ℝ
  have hv : v ∘ arg C q =ᶠ[near C (Point Q n)] state B 0 ∘ arg C q := h.mono fun _ hu => (solves hu.1).1.symm
  have hc : ∀ᶠ i in atTop, ‖v (hits C q i)‖ ≤ r := by
    have ht := (C.box.hits.mono_right C.box.ranges_le_nearby).prodMk
      (tendsto_const_nhds (x := (0 : Point Q n)))
    filter_upwards [C.domain,ht.eventually h] with i hi hh
    change Good B r (q (C.back (C.box.atHit i))+0) at hh
    rw [C.hit,C.back_coords hi,add_zero] at hh
    change |(q (z (C.σ i))).2| ≤ r
    rw [← (solves hh.1).1]
    exact hh.2 0 ⟨le_rfl,zero_le_one⟩
  exact (Step.linear v hc).congr hv

theorem end_step {r : ℝ} (h : ∀ᶠ u in near C (Point Q n), Good B r (arg C q u))
    (hh : Step C q (state B 1)) : Displaced C q (endpoint B.F) :=
  hh.done (h.mono fun _ hu => analytic_endpoint hu.1)

theorem high_damping (hb : B.weighted = false) (A : Key C q (select L) (space Q n))
    (T : Bridge.Clock C (W ∘ q ∘ C.back)) (hL : 0 ≤ A.value.2.2)
    (hp : dist A.value.1 p < H.ε) (ha : ‖A.value.2.1‖ < H.ε)
    (h : ∀ᶠ u in near C (Point Q n), Good B H.ε (arg C q u)) : Displaced C q (endpoint B.F) := by
  refine end_step B h (walk (R := fun u => Step C q (state B u)) (b := A.value.2.2) H.pos (begin_step B h) ?_)
  intro u d hd h₀ h₁ hl hs
  let k := cut B u d ∘ select L
  let M := cutZ B u d ∘ A.map
  let y := cut B u d A.value
  have hh : Tendsto (k ∘ arg C q) (near C (Point Q n)) (𝓝 y) := (continuous_cut B u d).continuousAt.tendsto.comp A.limit
  have hc : dist y (p,0,0) < H.ε := close_cut B u d hd.le h₀ h₁ hL hp ha hl
  have hj := (hh.dist tendsto_const_nhds).eventually_lt_const hc
  have hk : AnalyticAt ℂ M (center C (Point Q n)) := (analytic_cutZ B u d _).comp A.hol
  have he : M (center C (Point Q n)) = (space Q n).toC y := by
    simp only [M,comp_apply,A.starts,cutZ_real,y]
  let v : Point Q n →L[ℝ] ℝ := d • W
  have hv : Bridge.Clock C (v ∘ q ∘ C.back) := T.scale hd
  have hw := (high C q v hv).eventually_gt_atTop H.D.far
  refine hs.next v hv (slow H.D) (S := closedBall ((p,0,0),0) H.ε) isClosed_closedBall
    (fun w hw => isOpen_ball.mem_nhds (H.inside w hw)) hk he hh ?_
  filter_upwards [h,hj,hw] with w h hj hw
  refine ⟨?_,?_,stage B H hb h.1 h.2 hd h₀ h₁ hw hj.le⟩
  · simp only [M,k,comp_apply,A.same,cutZ_real]
  change dist (k (arg C q w),state B u (arg C q w)) ((p,0,0),0) ≤ H.ε
  rw [Prod.dist_eq,max_le_iff,dist_zero_right,Real.norm_eq_abs]
  exact ⟨hj.le,h.2 _ h₀⟩

end Hilbert16.Interior.Links.Relax
