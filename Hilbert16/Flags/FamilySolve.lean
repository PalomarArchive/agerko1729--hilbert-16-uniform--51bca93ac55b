module

public import Hilbert16.Flags.FamilyRoot

@[expose] public section

/-! Evaluation on a regular implicit branch preserves transfer expansions. -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Layout
open Transfer CompactJet RootContour
variable {α : Type*} {Y : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  [IsScalarTower ℝ ℂ Y] [CompleteSpace Y]
  {bg : Fin (n+1) → Y → ℂ} {y : Y} {b : ℂ} {D H : Tree n (Y × ℂ) (n+1)}

def liftBG (bg : Fin (n+1) → Y → ℂ) (X : Type) (j : Fin (n+1)) (p : Y × X) := bg j p.1

lemma Family.averageDivision {r : ℝ} (hr : 0 < r) {J : Set (Y × ℂ)} (hj : ∀ t ∈ sphere b r, J ∈ 𝓝 (y,t))
    (hd : L.Family (liftBG bg ℂ) J D) (hh : L.Family (liftBG bg ℂ) J H)
    (hn : ∀ t ∈ sphere b r, D.centerValue (y,t) ≠ 0) :
    ∃ G, L.LocalFamily bg y G ∧
      (∀ u, G.root u = mean (contour b hr.le) (fun t => fiber H u t / fiber D u t)) ∧
      (∀ u, G.centerValue u = mean (contour b hr.le) (fun t => baseFiber H u t / baseFiber D u t)) := by
  let S := sphere b r
  let W := {u | ∀ t ∈ S, (u,t) ∈ J ∧ D.centerValue (u,t) ≠ 0}
  have hw : W ∈ 𝓝 y := uniform S (P := fun u t => (u,t) ∈ J ∧ D.centerValue (u,t) ≠ 0)
    fun t ht => Filter.Eventually.and (hj _ ht)
      ((hd.analytic_center _ (mem_of_mem_nhds (hj _ ht))).continuousAt.eventually_ne (hn _ ht))
  have hk : W ×ˢ S ⊆ J := fun _ h => (h.1 _ h.2).1
  obtain ⟨G,hg,he,hf⟩ := (hh.restrict hk).division (hd.restrict hk) (fun _ h => (h.1 _ h.2).2)
  have : Nonempty S := ⟨⟨_,circleMap_mem_sphere b hr.le 0⟩⟩
  refine ⟨G.average (contour b hr.le),⟨W,hw,hg.average (contour b hr.le)⟩,?_,?_⟩
  · intro u; rw [Tree.average_root,he]; rfl
  intro u; rw [Tree.average_center,hf]; rfl

variable (v : L.ImplicitBranch bg y b D) (hd : L.LocalFamily (liftBG bg ℂ) (y,b) D)
include hd

theorem ImplicitBranch.evaluate (hh : L.LocalFamily (liftBG bg ℂ) (y,b) H) :
    ∃ G, L.LocalFamily bg y G ∧
      G.root =ᶠ[L.ambient bg y] (fun x => fiber H x (v.value x)) ∧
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
  have hA : L.Family (liftBG bg ℂ) J A := Family.atom le_rfl (fun _ _ => analyticAt_const)
  have ha (x) : fiber A x = fun _ => 1 := by
    funext t; simp [fiber,A,Tree.atom_root,Tree.atomFn]
  have hb (u) : baseFiber A u = fun _ => 1 := by funext t; simp [baseFiber,A,Tree.center_atom]
  obtain ⟨P,hP,hp,hp'⟩ := Family.averageDivision hr hc hD hH hn
  obtain ⟨Q,hQ,hq,hq'⟩ := Family.averageDivision hr hc hD hA hn
  have hq₀ : Q.centerValue y ≠ 0 := by
    rw [hq',hb,ht.self_of_nhds.mean (H := fun _ => 1) (fun _ _ => analyticAt_const)]
    exact div_ne_zero one_ne_zero ht.self_of_nhds.simple
  obtain ⟨G,hg,he,hf⟩ := hP.division hQ hq₀
  refine ⟨G,hg,?_,?_⟩
  · filter_upwards [hs,hH.analytic_fiber hj] with x hs hh
    rw [he,Pi.div_apply,hp,hq,ha]
    exact hs.read hh
  have hm := uniform (closedBall b r) (P := fun u t => (u,t) ∈ J) hj
  filter_upwards [ht,hm] with u ht hm
  rw [hf,Pi.div_apply,hp',hq',hb]
  exact ht.read (fun t ht => (hH.analytic_center _ (hm _ ht)).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl)

theorem ImplicitBranch.represents :
    ∃ G, L.LocalFamily bg y G ∧ G.root =ᶠ[L.ambient bg y] v.value ∧ G.centerValue =ᶠ[𝓝 y] v.center := by
  obtain ⟨H,hh,he,hf⟩ := LocalFamily.ordinary (L := L) (bg := liftBG bg ℂ) (y := (y,b)) analyticAt_snd
  obtain ⟨G,hg,hx,hy⟩ := v.evaluate hd hh
  simp only [fiber,he,comp_apply,append] at hx
  simp only [baseFiber,hf] at hy
  exact ⟨G,hg,hx,hy⟩

end Hilbert16.Flags.Layout

