module

public import Hilbert16.Interior.SceneSimple

@[expose] public section

/-! # Uniform terminal labeling for regular unweighted scalar boxes -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Dulac Diagonal

variable {d : ℕ} {U : Generic (RegularField d)} {t z : Point (RegularField d) → ℝ} {b : Bool}
  {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  {n : ℕ} {p : Q} {y : ℝ} {r : Fin n → ℚ} {a : RegularField d → Space Q n}
  {f : Space Q n × ℝ → ℝ}

theorem LocalFrame.unweighted (H : LocalFrame U t z b) (hr : ∀ i, r i ≠ 0)
    (hl : Tendsto (Damping.arg r a t) U.tested (𝓝 (p,0))) (hs : Tendsto z U.tested (𝓝 y))
    (ht : ∀ᶠ x in U.tested, Smooth t x ∧ Smooth z x)
    (he : ∀ᶠ x in U.tested, speed z x (x.1.V x.2) = f (Damping.arg r a t x,z x)*speed t x (x.1.V x.2))
    (ha : AnalyticAt ℝ f ((p,0),y)) (hv : f ((p,0),y) ≠ 0 ∨ Root.slope f ((p,0),y) ≠ 0) :
    covered U := by
  by_cases h : f ((p,0),y) = 0
  · obtain ⟨D⟩ := Root.normalize r 0 ha h (hv.resolve_left (not_not.mpr h))
    refine Damping.cover D H hl hs ht hr (B := fun _ => 1) (.of_forall fun _ => zero_lt_one) rfl ?_
    simpa only [Rat.cast_zero,zero_mul,Real.exp_zero,one_mul] using he
  let v := fun w : KernelArg Q n => ((w.1,w.2.1),w.2.2+y)
  let F := Scene.box r hr 0 (f ∘ v)
  let q := fun u => ((a u).1,(a u).2,(1:ℝ))
  let w := fun x => z x-y
  have hv : AnalyticAt ℝ v (p,0,0) :=
    (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)).prod
      ((analyticAt_snd.comp analyticAt_snd).add analyticAt_const)
  have ha' : AnalyticAt ℝ F.f (p,0,0) := ha.comp_of_eq hv (by simp [v])
  have hh (x) : argument F q t w x =
      ((Damping.arg r a t x).1,(Damping.arg r a t x).2,w x) :=
    Prod.ext rfl (Prod.ext (box_X _ _ _ _ (a x.1) _ _) rfl)
  have hz : Tendsto w U.tested (𝓝 0) := by simpa only [sub_self] using hs.sub_const y
  have hi : Tendsto (argument F q t w) U.tested (𝓝 (p,0,0)) :=
    (hl.fst_nhds.prodMk_nhds (hl.snd_nhds.prodMk_nhds hz)).congr' (.of_forall fun x => (hh x).symm)
  have hn : F.f (p,0,0) ≠ 0 := by simpa only [F,Scene.box,v,Function.comp_apply,zero_add] using h
  refine (H.shift y).box F q (box_grid r hr 0 (f ∘ v)) ha' hn hi (.of_forall fun _ => zero_le_one) ?_
  filter_upwards [he] with x hx
  change speed w x _ = F.gain _ _ * F.f (argument F q t w x) * _
  have hg : F.gain (q x.1) (t x) = 1 := by
    have he := box_gain r hr 0 (f ∘ v) (a x.1) 1 (t x)
    simpa only [Rat.cast_zero,zero_mul,Real.exp_zero,one_mul] using he
  rw [hg,hh,one_mul]
  simpa only [F,Scene.box,v,Function.comp_apply,Prod.mk.eta,w,sub_add_cancel,speed_sub] using hx

end Hilbert16.Interior.Scene
