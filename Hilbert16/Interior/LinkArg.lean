module

public import Hilbert16.Interior.LinkComplex
public import Hilbert16.Transfer.Charts.Extension
public import Hilbert16.Insertion.LinearBounded

@[expose] public section

/-! # Ordinary limit of bounded independent parameters -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Links
open Elimination Insertion Flags Flags.Layout Flags.Complexify Transfer
variable {n : ℕ} {z : ℕ → Fin n → ℝ} (C : Flagged z)
  {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] [NormedSpace ℝ Z] [IsScalarTower ℝ ℂ Z]
  (q : (Fin n → ℝ) →L[ℝ] X)

abbrev Env (X : Type) := (C.box.X × C.box.Y) × X
abbrev near (X : Type) [NormedAddCommGroup X] : Filter (Env C X) := C.box.nearby ×ˢ 𝓝 (0:X)

def arg (u : Env C X) := q (C.back u.1)+u.2

abbrev hits (i : ℕ) := q (z (C.σ i))

omit [FiniteDimensional ℝ X] in
theorem limit_hits {W : Type} {l : Filter W} {k : X → W} (h : Tendsto (k ∘ arg C q) (near C X) l) :
    Tendsto (k ∘ hits C q) atTop l := by
  refine (h.comp ((C.box.hits.mono_right C.box.ranges_le_nearby).prodMk tendsto_const_nhds)).congr' ?_
  filter_upwards [C.domain] with i hi
  change k (q (C.back (C.box.atHit i))+0) = _
  rw [C.hit,C.back_coords hi,add_zero]
  rfl

omit [FiniteDimensional ℝ X] in
theorem high (v : X →L[ℝ] ℝ) (H : Bridge.Clock C (v ∘ q ∘ C.back)) :
    Tendsto (v ∘ arg C q) (near C X) atTop := by
  have h : Tendsto (v ∘ q ∘ C.back) C.box.nearby atTop := by
    refine tendsto_atTop.mpr fun b => eventually_bind.mpr ?_
    filter_upwards [H.grows.eventually_gt_atTop b] with w hw
    have hc := v.continuous.continuousAt.comp (q.continuous.continuousAt.comp (C.analytic_back w).continuousAt)
    exact (hc.eventually (Ioi_mem_nhds hw)).mono fun _ h => h.le
  refine tendsto_atTop.mpr fun b => ?_
  have he : ∀ᶠ t in 𝓝 (0:X), -1 < v t := (v.continuous.tendsto 0).eventually_const_lt (by simp)
  filter_upwards [tendsto_fst.eventually (h.eventually_gt_atTop (b+1)),tendsto_snd.eventually he] with u hu ht
  change b ≤ v (q (C.back u.1)+u.2)
  rw [map_add]
  change b+1 < v (q (C.back u.1)) at hu
  linarith

structure Key (k : X →L[ℝ] Y) (D : RealForm Y Z) where
  value : Y
  map : Ordinary C X → Z
  hol : AnalyticAt ℂ map (center C X)
  starts : map (center C X) = D.toC value
  same : ∀ u : Env C X, map (eval C u.1 u.2).2 = D.toC (k (arg C q u))
  limit : Tendsto (k ∘ arg C q) (near C X) (𝓝 value)

theorem key (k : X →L[ℝ] Y) (D : RealForm Y Z) {M : ℝ}
    (h : ∀ᶠ i in atTop, ‖k (hits C q i)‖ ≤ M) : Nonempty (Key C q k D) := by
  obtain ⟨A,c,he⟩ := Bridge.linear_bounded C (k.comp q) h
  let a := cx (D.toC.comp A)
  let b := cx (D.toC.comp k)
  let K := fun y : Ordinary C X => a y.1 + D.toC c + b y.2
  have hu (w : C.box.Y) (t : X) : K (incline C.box.Y w,incline X t) = D.toC (A w + c + k t) := by
    simp only [K,a,b,cx_eq,ContinuousLinearMap.comp_apply,map_add]
  have ht (u : Env C X) : k (arg C q u) = A u.1.2 + c + k u.2 := by
    rw [arg,map_add,← he]
    rfl
  refine ⟨⟨A C.box.b+c,K,(((a.analyticAt _).comp analyticAt_fst).add analyticAt_const).add
    ((b.analyticAt _).comp analyticAt_snd),?_,fun u => ?_,?_⟩⟩
  · simpa only [map_zero,add_zero] using hu C.box.b 0
  · rw [point,ht]
    exact hu u.1.2 u.2
  have hb : Tendsto Prod.snd C.box.nearby (𝓝 C.box.b) := by
    refine tendsto_def.mpr fun s hs => eventually_bind.mpr ?_
    filter_upwards [tendsto_snd.eventually (eventually_eventually_nhds.mpr hs)] with w hw
    exact continuousAt_snd.eventually hw
  have ha : Tendsto (fun u : Env C X => A u.1.2+c) (near C X) (𝓝 (A C.box.b+c)) :=
    ((A.continuous.tendsto _).comp (hb.comp tendsto_fst)).add_const c
  have hk : Tendsto (fun u : Env C X => k u.2) (near C X) (𝓝 (k 0)) :=
    (k.continuous.tendsto _).comp tendsto_snd
  simpa only [map_zero,add_zero,← ht,Function.comp_def] using ha.add hk

end Hilbert16.Interior.Links
