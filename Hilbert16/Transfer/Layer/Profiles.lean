module

public import Hilbert16.Transfer.Layer.Germ

@[expose] public section

/-! A finite list of left and right layers in a common rate unit. -/

noncomputable section

namespace Hilbert16.Transfer.Layer

open Set Filter Topology Metric ODE
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

variable {I : Type} [Fintype I]

structure Weights (I : Type) where
  endAt : I → Bool
  power : I → ℕ
  nonzero : ∀ i, power i ≠ 0

namespace Weights

variable (T : Weights I) {a : Y → ℂ} {W : (Y × ℂ) × (I → ℂ) × ℂ → ℂ}
  {e : Y → I → ℂ} {y₀ : Y}

def layers (e : Y → I → ℂ) (x : Phase (Param Y)) (i : I) :=
  e x.1.1.1.1 i * (if T.endAt i then x.2.2 else x.2.1)^T.power i

def pull (e : Y → I → ℂ) (x : Phase (Param Y) × ℂ) :=
  ((x.1.1.1.1.1,x.1.1.2),T.layers e x.1,x.2)

def start (a : Y → ℂ) (p : Param Y) := a p.1.1

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] [Fintype I] in
lemma layers_zero (e : Y → I → ℂ) (u : Param Y × ℂ) : T.layers e (u,0,0) = 0 := by
  ext i
  simp [layers,T.nonzero]

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] [Fintype I] in
lemma layers_path (e : Y → I → ℂ) (p : Param Y) (q t : ℂ) (i : I) :
    T.layers e (path p q t) i = e p.1.1 i *
      Complex.exp (-(T.power i:ℂ)*q*(if T.endAt i then 1-t else t)) := by
  rw [layers,path_eq]
  split_ifs <;> rw [← Complex.exp_nat_mul] <;> ring_nf

lemma pull_hol {x : Phase (Param Y) × ℂ} (he : AnalyticAt ℂ e x.1.1.1.1.1) :
    AnalyticAt ℂ (T.pull e) x := by
  have h : AnalyticAt ℂ (fun x : Phase (Param Y) × ℂ => x.1.1.1.1.1) x :=
    analyticAt_fst.comp (analyticAt_fst.comp (analyticAt_fst.comp (analyticAt_fst.comp analyticAt_fst)))
  have hs : AnalyticAt ℂ (fun x : Phase (Param Y) × ℂ => x.1.1.2) x :=
    analyticAt_snd.comp (analyticAt_fst.comp analyticAt_fst)
  have ha : AnalyticAt ℂ (fun x : Phase (Param Y) × ℂ => x.1.2) x := analyticAt_snd.comp analyticAt_fst
  refine (h.prod hs).prod ((AnalyticAt.pi (fun i => ?_)).prod analyticAt_snd)
  have hi := ((ContinuousLinearMap.proj i : (I → ℂ) →L[ℂ] ℂ).analyticAt _).comp (he.comp_of_eq h rfl)
  unfold layers
  split_ifs
  · exact hi.mul ((analyticAt_snd.comp ha).fun_pow _)
  exact hi.mul ((analyticAt_fst.comp ha).fun_pow _)

theorem germ (he : AnalyticAt ℂ e y₀) (he₀ : e y₀ = 0) (ha : AnalyticAt ℂ a y₀) (ha₀ : a y₀ = 0)
    (hw : ∀ t : Time, AnalyticAt ℂ W ((y₀,clock t),0,0))
    (h₀ : ∀ t : Time, ∀ᶠ u in 𝓝 ((y₀,clock t),(0:ℂ)), W (u.1,0,u.2) = 0) :
    Germ y₀ (W ∘ T.pull e) (start a) := by
  have hy {x : Phase (Param Y)} (hx : x ∈ spine y₀) : x.1.1.1.1 = y₀ := hx.1.1.1.1
  have hl {x : Phase (Param Y)} (hx : x ∈ spine y₀) : T.layers e x = 0 := by
    ext i
    simp [layers,hy hx,he₀]
  have hs {x : Phase (Param Y)} (hx : x ∈ spine y₀) : ∃ t : Time, clock t = x.1.2 := hx.1.2
  have hg {x : Phase (Param Y)} (hx : x ∈ spine y₀) : AnalyticAt ℂ (W ∘ T.pull e) (x,0) := by
    obtain ⟨t,ht⟩ := hs hx
    exact (hw t).comp_of_eq (T.pull_hol (x := (x,0)) (by simpa [hy hx] using he)) (by simp [pull,hy hx,hl hx,ht])
  have hv {x : Phase (Param Y)} (hx : x ∈ spine y₀) : (fun z => (W ∘ T.pull e) (x,z)) =ᶠ[𝓝 0] 0 := by
    obtain ⟨t,ht⟩ := hs hx
    have hu : ContinuousAt (fun z : ℂ => ((y₀,clock t),z)) 0 := continuousAt_const.prodMk continuousAt_id
    filter_upwards [hu.eventually (h₀ t)] with z hz
    simpa [pull,hy hx,hl hx,ht] using hz
  refine ⟨?_,fun _ hx => hg hx,fun _ hx => (hv hx).self_of_nhds,?_,?_⟩
  · intro x hx
    exact ⟨ha.comp_of_eq (analyticAt_fst.comp analyticAt_fst) (hy hx),by simp [start,hy hx,ha₀]⟩
  · intro x hx
    rw [← (slope_deriv (hg hx)).deriv,(hv hx).deriv_eq]
    simp
  intro x hx
  obtain ⟨t,ht⟩ := hs hx
  let b := fun w : Phase (Param Y) × ℂ => ((w.1.1.1.1.1,w.1.1.2),w.2)
  have hb : Tendsto b (𝓝 (x,0)) (𝓝 ((y₀,clock t),0)) := by
    have hc : Continuous b := by unfold b; fun_prop
    simpa [b,hy hx,ht] using hc.tendsto (x,0)
  filter_upwards [hb.eventually (h₀ t)] with w hw
  simpa [origin,pull,T.layers_zero,b] using hw

end Weights
end Hilbert16.Transfer.Layer

