module

public import Hilbert16.Flags.SignedChange

@[expose] public section

/-! An arbitrary signed readout on a regular implicit branch
may have unbounded growth. Division on the contour uses only
the reciprocal of the normalized pivot. -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Layout
open Transfer CompactJet RootContour
variable {α : Type*} {Y : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] [LocallyCompactSpace Y]
  {bg : Fin (n+1) → Y → ℂ} {y : Y} {b : ℂ} {D H : Tree n (Y × ℂ) (n+1)}

omit [CompleteSpace Y] [LocallyCompactSpace Y] in
lemma Development.division {J : Set Y} {D E : Tree n Y (n+1)} (hd : L.Development bg J D)
    (he : L.Resolved bg J E) (hj : IsCompact J) (hn : ∀ y ∈ J, E.centerValue y ≠ 0) :
    ∃ H, L.Development bg J H ∧ H.root = D.root/E.root := by
  let A : Tree n Y (n+1) := Tree.atom le_rfl 0 (fun _ => 1)
  have hA : L.Resolved bg J A := Resolved.atom le_rfl (fun _ _ => analyticAt_const)
  obtain ⟨V,hv,hu,_⟩ := hA.division he hj hn
  refine ⟨D.product V,hd.product hv.signed,?_⟩
  rw [Tree.product_root,hu]
  funext x
  simp [A,Tree.atom_root,Tree.atomFn,div_eq_mul_inv]

omit [CompleteSpace Y] in
lemma LocalSigned.division {D E : Tree n Y (n+1)} (hd : L.LocalSigned bg y D)
    (he : L.LocalResolved bg y E) (hn : E.centerValue y ≠ 0) :
    ∃ H, L.LocalSigned bg y H ∧ H.root = D.root/E.root := by
  let J := {t | t ∈ hd.choose ∧ t ∈ he.choose ∧ E.centerValue t ≠ 0}
  have hj : J ∈ 𝓝 y := inter_mem hd.choose_spec.1 (inter_mem he.choose_spec.1 (he.analytic_center.continuousAt.eventually_ne hn))
  obtain ⟨V,hv,hc,hs⟩ := compact_refine hj
  obtain ⟨H,hH,hh⟩ := Development.division (hd.choose_spec.2.restrict (K := V) (fun _ hx => (hs hx).1))
    (he.choose_spec.2.restrict (fun _ hx => (hs hx).2.1)) hc (fun _ hx => (hs hx).2.2)
  exact ⟨H,⟨V,hv,hH⟩,hh⟩

lemma Development.averageDivision {r : ℝ} (hr : 0 < r) {J : Set (Y × ℂ)} (hj : ∀ t ∈ sphere b r, J ∈ 𝓝 (y,t))
    (hd : L.Resolved (liftBG bg ℂ) J D) (hh : L.Development (liftBG bg ℂ) J H)
    (hn : ∀ t ∈ sphere b r, D.centerValue (y,t) ≠ 0) :
    ∃ G, L.LocalSigned bg y G ∧
      (∀ u, G.root u = mean (contour b hr.le) (fun t => fiber H u t / fiber D u t)) := by
  let S := sphere b r
  let W := {u | ∀ t ∈ S, (u,t) ∈ J ∧ D.centerValue (u,t) ≠ 0}
  have hw : W ∈ 𝓝 y := uniform S (P := fun u t => (u,t) ∈ J ∧ D.centerValue (u,t) ≠ 0)
    fun t ht => Filter.Eventually.and (hj _ ht)
      ((hd.analytic_center _ (mem_of_mem_nhds (hj _ ht))).continuousAt.eventually_ne (hn _ ht))
  obtain ⟨V,hv,hV,hW⟩ := compact_refine hw
  have hk : V ×ˢ S ⊆ J := fun _ h => (hW h.1 _ h.2).1
  obtain ⟨G,hg,he⟩ := (hh.restrict hk).division (hd.restrict hk) (hV.prod (isCompact_sphere _ _)) (fun _ h => (hW h.1 _ h.2).2)
  have : Nonempty S := ⟨⟨_,circleMap_mem_sphere b hr.le 0⟩⟩
  refine ⟨G.average (contour b hr.le),⟨V,hv,hg.average _⟩,?_⟩
  intro u; rw [Tree.average_root,he]; rfl

variable (v : L.CoreSolution bg y b D.root D.centerValue) (hd : L.LocalResolved (liftBG bg ℂ) (y,b) D)
include hd

theorem CoreSolution.evaluate_signed (hh : L.LocalSigned (liftBG bg ℂ) (y,b) H) :
    ∃ G, L.LocalSigned bg y G ∧
      G.root =ᶠ[L.interiorFilter bg y] (fun x => fiber H x (v.value x)) := by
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
  obtain ⟨P,hP,hp⟩ := Development.averageDivision hr hc hD hH hn
  obtain ⟨Q,hQ,hq,hq'⟩ := Resolved.averageDivision hr hc hD hA hn
  have hq₀ : Q.centerValue y ≠ 0 := by
    rw [hq',hb,ht.self_of_nhds.mean (H := fun _ => 1) (fun _ _ => analyticAt_const)]
    exact div_ne_zero one_ne_zero ht.self_of_nhds.simple
  obtain ⟨G,hg,he⟩ := hP.division hQ hq₀
  refine ⟨G,hg,?_⟩
  filter_upwards [hs,compact_interior (fun t ht => hH.interior_hol (hj t ht))] with w hs hh
  rw [he,Pi.div_apply,hp,hq,ha]
  apply hs.read
  intro t ht
  have hw : AnalyticAt ℂ (fun t => append (w,t)) t := by
    have h₁ : AnalyticAt ℂ (fun _ : ℂ => w.1) t := analyticAt_const
    have h₂ : AnalyticAt ℂ (fun _ : ℂ => w.2) t := analyticAt_const
    exact h₁.prod (h₂.prod analyticAt_id)
  exact (hh t ht).comp_of_eq hw rfl

end Hilbert16.Flags.Layout



