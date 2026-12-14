module

public import Hilbert16.Interior.SectorSeparate
public import Hilbert16.Interior.SectorInputs

@[expose] public section

/-! # Reading every independent derivative on a separated real passage -/

noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Action
open Elimination
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {n N : ℕ} {z : ℕ → Fin N → ℝ} {C : Flagged z}
    {q : (Fin N → ℝ) →L[ℝ] Point Q n} {p : Q} {b e r a : ℝ}
open Flags.Layout.Canvas
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X]
    (D : Transfer.RealForm Q X) (F : Contour.Journey (Contour.Input X n) X (Contour.Amps n))
    {U : Set (X × Contour.Amps n × ℂ × ℂ)} {A M : ℝ}
    {H : Additive.Input Q n × Dulac.Plane → ℝ} {V : ℝ → Point Q n → Prop}

structure Available (x : X) (d : ℝ) (v : Context X n) : Prop where
  param : dist v.1 x < d
  amp : ‖v.2.1‖ < d
  delta : ‖v.2.2.1‖ < Contour.width
  state : ‖v.2.2.2‖ < d

omit [NormedSpace ℂ X] [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X] in
lemma available {x : X} {d : ℝ} (hd : 0 < d) : ∀ᶠ v : Context X n in 𝓝 (x,0,0), Available x d v := by
  have h (y : Context X n) : ContinuousAt (fun v : Context X n => ‖v.2.2.1‖) y := continuousAt_snd.snd.fst.norm
  filter_upwards [ball_mem_nhds _ hd,(h (x,0,0)).tendsto.eventually_lt_const (by simpa using Contour.width_pos)]
    with v hv hu
  simp only [mem_ball,Prod.dist_eq,dist_zero_right,Prod.norm_def,max_lt_iff] at hv
  exact ⟨hv.1,hv.2.1,hu,hv.2.2.2⟩

theorem beyond_of_actions [CompleteSpace X] {d : ℝ} (hA : 0 < A) (ha : 1 ≤ a) (hM : 0 < M)
    (hU : U∈𝓝 (D.toC p,0,0)) (hs : ∀ y∈U,Available (D.toC p) d y) (hF : Actions F a U)
    (hT : Contour.Transfers F A a d (D.toC p))
    (he : ∀ {r x},r ≤ M → dist (nearArgs x) (p,0,0) ≤ r → V r x →
      Contour.Admissible true A (Contour.realSite x.1.2.2) → F.Safe (Contour.cast D x) →
      F.finish (Contour.cast D x) = ↑(endpoint H x))
    (hv : ∀ {r x},V r x → x∈valid H) : Beyond H V p := by
  have hh : ∀ᶠ y in 𝓝 ((p,0,0) : Ordinary Q n),(typed D n).toC y ∈ interior U := by
    refine ((typed D n).toC.continuous.tendsto _).eventually ?_
    rw [typed_zero]
    exact interior_mem_nhds.mpr hU
  obtain ⟨ρ,hρ,hx⟩ := Metric.eventually_nhds_iff.mp hh
  refine ⟨min ρ M,lt_min hρ hM,2*a+1,by linarith,?_⟩
  intro N z C q b e r hb hr hr' hit good T ht l
  have hl : 2*a < b := by linarith
  have hp : 0 < b := by linarith
  have h₀ : r < ρ := hr'.trans_le (min_le_left _ _)
  have h₁ : r ≤ M := hr'.le.trans (min_le_right _ _)
  have h₂ : Step C q (endpoint H) := by
    refine step_of_actions D F hit hp hl T ht (fun _ hy => hx (hy.trans_lt (hr.trans h₀)))
      (fun _ h => (hs _ h).delta) hF ?_
    filter_upwards [hit.narrow hp hr T,good,separation T hit hp ht,(high C q L T).eventually (pivot_small A)]
      with w hw hg hq hu
    let x := arg C q w
    have hy := hs _ (interior_subset (hx (hw.1.trans_lt h₀)))
    have hf : a < lower x := lt_of_lt_of_le (by linarith : a<b/2) hw.2.1
    have hd : ‖(x.1.2.2.2.2:ℂ)‖ < Contour.width := hy.delta
    have hC := real_allowed hA (ha.trans_lt hf) hq hu (by simpa using hd)
    refine he h₁ hw.1 hg hC (hT true _ ⟨hC,?_,hy.param,hy.amp⟩ hy.state)
    change a < ‖(lower x:ℂ)‖
    simpa [abs_of_pos (zero_lt_one.trans (ha.trans_lt hf))] using hf
  exact (h₂.done (good.mono fun _ h => analytic_endpoint (hv h))).read l

end Hilbert16.Interior.Links.Action
