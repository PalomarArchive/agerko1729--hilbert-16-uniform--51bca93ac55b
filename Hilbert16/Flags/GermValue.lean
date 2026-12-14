module

public import Hilbert16.Flags.FamilySolve

@[expose] public section

/-! Paired actual and limiting values of transfer germs. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type*} {X Y E Z I : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  (bg : Fin (n+1) → Y → ℂ) (y : Y)

def GermValue (F : Point n Y → ℂ) (g : Y → ℂ) := ∃ D, L.LocalFamily bg y D ∧
  D.root =ᶠ[L.ambient bg y] F ∧ D.centerValue =ᶠ[𝓝 y] g

variable [NormedAddCommGroup E] [NormedSpace ℂ E]

def GermMap (F : Point n Y → E) (g : Y → E) :=
  ∀ p : E →L[ℂ] ℂ, L.GermValue bg y (p ∘ F) (p ∘ g)

variable {L bg y} {F G : Point n Y → ℂ} {g u : Y → ℂ}

lemma LocalFamily.germ {D : Tree n Y (n+1)} (h : L.LocalFamily bg y D) :
    L.GermValue bg y D.root D.centerValue := ⟨D,h,.rfl,.rfl⟩

lemma GermValue.congr (h : L.GermValue bg y F g) (he : F =ᶠ[L.ambient bg y] G) (hc : g =ᶠ[𝓝 y] u) :
    L.GermValue bg y G u := by
  obtain ⟨D,hd,hf,hg⟩ := h
  exact ⟨D,hd,hf.trans he,hg.trans hc⟩

lemma GermValue.analytic (h : L.GermValue bg y F g) : AnalyticAt ℂ g y := by
  obtain ⟨D,hd,_,he⟩ := h
  exact hd.analytic_center.congr he

lemma GermValue.limit (h : L.GermValue bg y F g) : Tendsto F (L.ambient bg y) (𝓝 (g y)) := by
  obtain ⟨D,hd,hf,hg⟩ := h
  rw [← hg.self_of_nhds]
  exact hd.ambient_limit.congr' hf

theorem GermValue.operation [Fintype I] [DecidableEq I]
    {F : Point n Y → I → ℂ} {g : Y → I → ℂ} {u : (I → ℂ) → ℂ}
    (h : ∀ i, L.GermValue bg y (fun x => F x i) (fun x => g x i)) (ha : AnalyticAt ℂ u (g y)) :
    L.GermValue bg y (u ∘ F) (u ∘ g) := by
  choose D hd hf hg using h
  have hc : Tree.tipFeed D =ᶠ[𝓝 y] g := by
    filter_upwards [eventually_all.mpr hg] with x hx
    rw [Tree.center_feed]
    exact funext hx
  rw [← hc.self_of_nhds] at ha
  refine ⟨_,LocalFamily.operation hd ha,?_,?_⟩
  · rw [Tree.operation_root]
    exact (eventually_all.mpr hf).mono fun _ h => congrArg u (funext h)
  rw [Tree.center_operation]
  exact hc.fun_comp u

lemma GermValue.apply (h : L.GermValue bg y F g) {v : ℂ → ℂ} (ha : AnalyticAt ℂ v (g y)) :
    L.GermValue bg y (v ∘ F) (v ∘ g) := by
  let p : (Unit → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj ()
  exact GermValue.operation (F := fun x _ => F x) (g := fun x _ => g x)
    (u := v ∘ p) (fun _ => h) (ha.comp_of_eq (p.analyticAt _) rfl)

lemma GermValue.toMap (h : L.GermValue bg y F g) : L.GermMap bg y F g := fun p => h.apply (p.analyticAt _)

lemma GermMap.scalar (h : L.GermMap bg y F g) : L.GermValue bg y F g := h (ContinuousLinearMap.id ℂ ℂ)

theorem GermMap.pi [Fintype I] [DecidableEq I] {F : Point n Y → I → ℂ} {g : Y → I → ℂ}
    (h : ∀ i, L.GermValue bg y (fun x => F x i) (fun x => g x i)) :
    L.GermMap bg y F g := fun p => GermValue.operation h (p.analyticAt _)

variable [NormedAddCommGroup Z] [NormedSpace ℂ Z] {V : Point n Y → E} {v : Y → E}

lemma GermMap.map (h : L.GermMap bg y V v) (p : E →L[ℂ] Z) :
    L.GermMap bg y (p ∘ V) (p ∘ v) := fun q => h (q.comp p)

lemma GermValue.ordinary [IsScalarTower ℝ ℂ Y] (ha : AnalyticAt ℂ g y) :
    L.GermValue bg y (g ∘ Prod.snd) g := by
  obtain ⟨D,hd,he,hf⟩ := LocalFamily.ordinary (L := L) (bg := bg) ha
  rw [← he,← hf]
  exact hd.germ

variable [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X]
  [IsScalarTower ℝ ℂ X] [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] {x : X} {r : X → Y}

theorem GermValue.pull (h : L.GermValue bg (r x) F g) (ha : AnalyticAt ℂ r x) :
    L.GermValue (fun i => bg i ∘ r) x (F ∘ Prod.map id r) (g ∘ r) := by
  obtain ⟨D,hd,he,hf⟩ := h
  refine ⟨D.mapOrd r,hd.mapOrd ha,?_,?_⟩
  · rw [Tree.mapOrd_root]
    exact he.comp_tendsto (L.ambient_map bg ha)
  rw [Tree.mapOrd_center]
  exact hf.comp_tendsto ha.continuousAt.tendsto

theorem GermMap.pull (h : L.GermMap bg (r x) V v) (ha : AnalyticAt ℂ r x) :
    L.GermMap (fun i => bg i ∘ r) x (V ∘ Prod.map id r) (v ∘ r) := fun p => (h p).pull ha

end Hilbert16.Flags.Layout

