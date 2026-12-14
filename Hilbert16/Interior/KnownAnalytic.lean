module

public import Hilbert16.Interior.KnownPowers

@[expose] public section

/-! # Restricted analytic expressions on independent compact boxes -/

noncomputable section
open Set Metric
namespace Hilbert16.Projection.Known

variable {α E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

theorem boundedGraph (q : ι → E → ℝ) (hq : ∀ i x, AnalyticAt ℝ (q i) x)
    {U K : Set E} (hu : ∀ x, x ∈ U ↔ ∀ i, 0 < q i x) (hk : IsCompact K) (hi : U ⊆ K)
    (f : E → F) (hf : AnalyticOnNhd ℝ f K) : Known (fun _ : α => U) (fun _ => f) := by
  let P := Fin 0 → ℝ
  let B : Domain (P × E) := Domain.whole
  let g := fun i (x : P × E) => q i x.2
  have hg (i x) : AnalyticAt ℝ (g i) x := (hq _ _).comp analyticAt_snd
  let D := fun i => B.restrict (g i) (fun x _ => hg i x)
  let V := Domain.all D
  let L := ({0}:Set P) ×ˢ K
  have hd (x) : x ∈ V.U ↔ x.2 ∈ U := by
    rw [Domain.mem_all,hu]
    exact forall_congr' fun _ => ⟨And.right,fun h => ⟨mem_univ _,h⟩⟩
  have hL (z) (hz : z ∈ V.U) : z ∈ L := ⟨Subsingleton.elim ..,hi ((hd _).mp hz)⟩
  let u := fun x : P × E => (x.2,f x.2)
  let G : Datum P E ℝ := ⟨V,fun _ => 0,fun _ _ => analyticAt_const⟩
  have hm (i j z) : AnalyticAt ℝ ((D i).g j) z := by
    exact Fin.cases (hg _ _) (fun k => Fin.elim0 k) j
  have hh : CompactData G u L :=
    ⟨isCompact_singleton.prod hk,hL,fun _ _ => analyticAt_const,fun j z _ => hm _ _ z,
      fun z hz => analyticAt_snd.prod ((hf _ hz.2).comp analyticAt_snd)⟩
  have h := (Presented.basic (Basic.of_data G (fun _ : α => 0) u L hh)).encoded
  unfold Known
  convert h using 1
  ext a z
  constructor
  · exact fun h => ⟨z.1,⟨(hd _).mpr h.1,rfl⟩,Prod.ext rfl h.2.symm⟩
  rintro ⟨x,hx,rfl⟩
  exact ⟨(hd _).mp hx.1,rfl⟩

theorem polydisc {c : ι → ℂ} {r : ℝ} (hr : 0 < r) {f : (ι → ℂ) → F}
    (hf : AnalyticOnNhd ℝ f (closedBall c r)) :
    Known (fun _ : α => ball c r) (fun _ => f) := by
  let q := fun i (z : ι → ℂ) => r^2 - Complex.normSq (z i - c i)
  have hq (i z) : AnalyticAt ℝ (q i) z := by
    have hu : AnalyticAt ℝ (fun w : ι → ℂ => w i-c i) z :=
      ((ContinuousLinearMap.proj i : (ι → ℂ) →L[ℝ] ℂ).analyticAt _).sub analyticAt_const
    have h₁ := (Complex.reCLM.analyticAt _).comp hu
    have h₂ := (Complex.imCLM.analyticAt _).comp hu
    exact analyticAt_const.sub ((h₁.mul h₁).add (h₂.mul h₂))
  refine boundedGraph q hq ?_ (isCompact_closedBall _ _) ball_subset_closedBall f hf
  intro x
  rw [mem_ball,dist_pi_lt_iff hr]
  refine forall_congr' fun i => ?_
  simp only [dist_eq_norm,q,sub_pos,← Complex.sq_norm,sq_lt_sq₀ (norm_nonneg _) hr.le]

end Hilbert16.Projection.Known

