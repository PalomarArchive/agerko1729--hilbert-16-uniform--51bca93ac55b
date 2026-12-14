module

public import Hilbert16.Flags.LocalResolved

@[expose] public section

/-! Evaluation on a regular implicit branch preserves signed presentations after trimming. -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Layout
open Transfer CompactJet RootContour
variable {α : Type*} {Y : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] [LocallyCompactSpace Y]
  {bg : Fin (n+1) → Y → ℂ} {y : Y} {b : ℂ} {D H : Tree n (Y × ℂ) (n+1)}

lemma Resolved.averageDivision {r : ℝ} (hr : 0 < r) {J : Set (Y × ℂ)} (hj : ∀ t ∈ sphere b r, J ∈ 𝓝 (y,t))
    (hd : L.Resolved (liftBG bg ℂ) J D) (hh : L.Resolved (liftBG bg ℂ) J H)
    (hn : ∀ t ∈ sphere b r, D.centerValue (y,t) ≠ 0) :
    ∃ G, L.LocalResolved bg y G ∧
      (∀ u, G.root u = mean (contour b hr.le) (fun t => fiber H u t / fiber D u t)) ∧
      (∀ u, G.centerValue u = mean (contour b hr.le) (fun t => baseFiber H u t / baseFiber D u t)) := by
  let S := sphere b r
  let W := {u | ∀ t ∈ S, (u,t) ∈ J ∧ D.centerValue (u,t) ≠ 0}
  have hw : W ∈ 𝓝 y := uniform S (P := fun u t => (u,t) ∈ J ∧ D.centerValue (u,t) ≠ 0)
    fun t ht => Filter.Eventually.and (hj _ ht)
      ((hd.analytic_center _ (mem_of_mem_nhds (hj _ ht))).continuousAt.eventually_ne (hn _ ht))
  obtain ⟨V,hv,hV,hW⟩ := compact_refine hw
  have hk : V ×ˢ S ⊆ J := fun _ h => (hW h.1 _ h.2).1
  obtain ⟨G,hg,he,hf⟩ := (hh.restrict hk).division (hd.restrict hk) (hV.prod (isCompact_sphere _ _)) (fun _ h => (hW h.1 _ h.2).2)
  have : Nonempty S := ⟨⟨_,circleMap_mem_sphere b hr.le 0⟩⟩
  refine ⟨G.average (contour b hr.le),⟨V,hv,hg.signed.average _,hg.clean.average _⟩,?_,?_⟩
  · intro u; rw [Tree.average_root,he]; rfl
  intro u; rw [Tree.average_center,hf]; rfl

omit [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] [LocallyCompactSpace Y] in
lemma CoreSolution.shrink (v : L.CoreSolution bg y b D.root D.centerValue) {r : ℝ} (hr : 0 < r) (hl : r ≤ v.radius) :
    (∀ᶠ w in L.interiorFilter bg y, Simple b r (fiber D w) (v.value w)) ∧
      ∀ᶠ u in 𝓝 y, Simple b r (baseFiber D u) (v.center u) := by
  have he {F : ℂ → ℂ} {a : ℂ} (ha : Simple b v.radius F a) (ht : a ∈ ball b r) : Simple b r F a :=
    ⟨ht,ha.analytic.mono (closedBall_subset_closedBall hl),ha.zero,ha.simple,
      fun _ ht => ha.unique _ (closedBall_subset_closedBall hl ht)⟩
  have hc : Tendsto v.center (𝓝 y) (𝓝 b) := by
    have ht := v.admitted.at_base.1.continuousAt.tendsto
    rw [v.base] at ht
    exact ht
  have hl := v.admitted.at_base.2.2
  rw [v.base] at hl
  exact ⟨(v.solves.self_of_nhds.and (hl.eventually (ball_mem_nhds _ hr))).mono (fun _ h => he h.1 h.2),
    (v.central.and (hc.eventually (ball_mem_nhds _ hr))).mono (fun _ h => he h.1 h.2)⟩

variable (v : L.CoreSolution bg y b D.root D.centerValue) (hd : L.LocalResolved (liftBG bg ℂ) (y,b) D)
include hd

theorem CoreSolution.evaluate (hh : L.LocalResolved (liftBG bg ℂ) (y,b) H) :
    ∃ G, L.LocalResolved bg y G ∧
      G.root =ᶠ[L.interiorFilter bg y] (fun x => fiber H x (v.value x)) ∧
      G.centerValue =ᶠ[𝓝 y] (fun u => baseFiber H u (v.center u)) := by
  let J := hd.choose ∩ hh.choose
  obtain ⟨R,hR,ht⟩ := near_disc (show J ∈ 𝓝 (y,b) from inter_mem hd.choose_spec.1 hh.choose_spec.1)
  let r := min R v.radius
  have hr : 0 < r := lt_min hR v.pos
  have hj : ∀ t ∈ closedBall b r, J ∈ 𝓝 (y,t) :=
    fun _ hu => ht _ (closedBall_subset_closedBall (min_le_left _ _) hu)
  have hc : ∀ t ∈ sphere b r, J ∈ 𝓝 (y,t) := fun _ hu => hj _ (sphere_subset_closedBall hu)
  have hD := hd.choose_spec.2.restrict (K := J) inter_subset_left
  have hH := hh.choose_spec.2.restrict (K := J) inter_subset_right
  obtain ⟨hs,ht⟩ := v.shrink hr (min_le_right _ _)
  have hn : ∀ t ∈ sphere b r, D.centerValue (y,t) ≠ 0 := fun _ hu => ht.self_of_nhds.circle hu
  let A : Tree n (Y × ℂ) (n+1) := Tree.atom le_rfl 0 (fun _ => 1)
  have hA : L.Resolved (liftBG bg ℂ) J A := Resolved.atom le_rfl (fun _ _ => analyticAt_const)
  have ha (x) : fiber A x = fun _ => 1 := by
    funext t; simp [fiber,A,Tree.atom_root,Tree.atomFn]
  have hb (u) : baseFiber A u = fun _ => 1 := by funext t; simp [baseFiber,A,Tree.center_atom]
  obtain ⟨P,hP,hp,hp'⟩ := Resolved.averageDivision hr hc hD hH hn
  obtain ⟨Q,hQ,hq,hq'⟩ := Resolved.averageDivision hr hc hD hA hn
  have hq₀ : Q.centerValue y ≠ 0 := by
    rw [hq',hb,ht.self_of_nhds.mean (H := fun _ => 1) (fun _ _ => analyticAt_const)]
    exact div_ne_zero one_ne_zero ht.self_of_nhds.simple
  obtain ⟨G,hg,he,hf⟩ := hP.division hQ hq₀
  refine ⟨G,hg,?_,?_⟩
  · filter_upwards [hs,CoreLimit.fiber (fun t ht => hH.limit (hj t ht))] with x hs hh
    rw [he,Pi.div_apply,hp,hq,ha]
    exact hs.read hh
  have hm := uniform (closedBall b r) (P := fun u t => (u,t) ∈ J) hj
  filter_upwards [ht,hm] with u ht hm
  rw [hf,Pi.div_apply,hp',hq',hb]
  exact ht.read (fun t ht => (hH.analytic_center _ (hm _ ht)).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl)

theorem CoreSolution.represents :
    ∃ G, L.LocalResolved bg y G ∧ G.root =ᶠ[L.interiorFilter bg y] v.value ∧ G.centerValue =ᶠ[𝓝 y] v.center := by
  obtain ⟨H,hh,he,hf⟩ := LocalResolved.ordinary (L := L) (bg := liftBG bg ℂ) (y := (y,b)) analyticAt_snd
  obtain ⟨G,hg,hx,hy⟩ := v.evaluate hd hh
  simp only [fiber,he,comp_apply,append] at hx
  simp only [baseFiber,hf] at hy
  exact ⟨G,hg,hx,hy⟩

end Hilbert16.Flags.Layout


