module

public import Hilbert16.Flags.NearInterior

@[expose] public section

/-! Local holomorphic operations at a common ordinary center. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type*} {X Y I : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  (bg : Fin (n+1) → Y → ℂ) (y : Y)

structure Resolved (J : Set Y) (D : Tree n Y (n+1)) : Prop where
  signed : L.Development bg J D
  clean : D.Clean

def LocalResolved (D : Tree n Y (n+1)) := ∃ J ∈ 𝓝 y, L.Resolved bg J D

variable {L bg y} {J K : Set Y} {D E : Tree n Y (n+1)} {G : I → Tree n Y (n+1)}

lemma Resolved.restrict (h : L.Resolved bg J D) (hk : K ⊆ J) : L.Resolved bg K D :=
  ⟨h.signed.restrict hk,h.clean⟩

lemma Resolved.analytic_center (h : L.Resolved bg J D) : AnalyticOnNhd ℂ D.centerValue J := by
  rw [Tree.center_array]
  exact h.signed.legal.analytic_array _

theorem Development.interior_hol (h : L.Development bg J D) (hj : J ∈ 𝓝 y) :
    ∀ᶠ w in L.interiorFilter bg y, AnalyticAt ℂ D.root w := by
  obtain ⟨k,hk⟩ := h.tests
  refine ⟨J,hj,k,?_⟩
  filter_upwards [hk] with A ha β m _ B U p T ord K hi
  have hh := (ha T hi).hol
  rw [T.delay_points,add_zero] at hh
  exact hh.filter_mono (T.core_zone _ _ ⟨one_pos,le_rfl⟩)

theorem Resolved.limit (h : L.Resolved bg J D) (hj : J ∈ 𝓝 y) : L.CoreLimit bg y D.root D.centerValue := by
  refine ⟨h.analytic_center _ (mem_of_mem_nhds hj),h.signed.interior_hol hj,?_⟩
  obtain ⟨_,he⟩ := h.clean.first_zero h.signed.legal
  have hh := h.signed.tree.interior_limit he.cleared hj
  rw [← Tree.center_array] at hh
  exact hh.congr' (.of_forall fun _ => by simp [powerFn])

lemma LocalResolved.core (h : L.LocalResolved bg y D) : L.CoreValue bg y D.root D.centerValue :=
  (eventually_eventually_nhds.mpr h.choose_spec.1).mono fun _ hj => h.choose_spec.2.limit hj

theorem Resolved.operation [Fintype I] [DecidableEq I] {F : (I → ℂ) → ℂ}
    (h : ∀ i, L.Resolved bg J (G i)) (hc : IsCompact J) (ha : ∀ y ∈ J, AnalyticAt ℂ F (Tree.tipFeed G y)) :
    L.Resolved bg J (Tree.operation G (fun i => (h i).clean) F) :=
  ⟨Development.operation (fun i => (h i).signed) _ hc ha,Tree.operation_clean _ _ _⟩

lemma Resolved.atom [IsScalarTower ℝ ℂ Y] {e : Exponent (n+1)} (he : 0 ≤ e)
    {g : Y → ℂ} (hg : AnalyticOnNhd ℂ g J) : L.Resolved bg J (Tree.atom le_rfl e g) :=
  ⟨Development.atom _ hg,Tree.clean_atom _ he _⟩

lemma compact_refine {Z : Type*} [TopologicalSpace Z] [LocallyCompactSpace Z] {z : Z} {V : Set Z}
    (h : V ∈ 𝓝 z) : ∃ U ∈ 𝓝 z, IsCompact U ∧ U ⊆ V := by
  obtain ⟨S,hs,hS,hk⟩ := exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr h)
  exact ⟨S,mem_interior_iff_mem_nhds.mp hS,hs,hk.trans interior_subset⟩

lemma LocalResolved.clean (h : L.LocalResolved bg y D) : D.Clean := h.choose_spec.2.clean

lemma LocalResolved.analytic_center (h : L.LocalResolved bg y D) : AnalyticAt ℂ D.centerValue y :=
  h.choose_spec.2.analytic_center _ (mem_of_mem_nhds h.choose_spec.1)

lemma LocalResolved.common [Finite I] (h : ∀ i, L.LocalResolved bg y (G i)) :
    ∃ J ∈ 𝓝 y, ∀ i, L.Resolved bg J (G i) :=
  ⟨{x | ∀ i, x ∈ (h i).choose},eventually_all.mpr (fun i => (h i).choose_spec.1),
    fun i => (h i).choose_spec.2.restrict (fun _ hu => hu i)⟩

theorem LocalResolved.operation [LocallyCompactSpace Y] [Fintype I] [DecidableEq I] {F : (I → ℂ) → ℂ}
    (h : ∀ i, L.LocalResolved bg y (G i)) (ha : AnalyticAt ℂ F (Tree.tipFeed G y)) :
    L.LocalResolved bg y (Tree.operation G (fun i => (h i).clean) F) := by
  obtain ⟨J,hj,hg⟩ := LocalResolved.common h
  have ht := (Tree.analytic_tipFeed G (fun i => (hg i).signed.legal) _ (mem_of_mem_nhds hj)).continuousAt
  let K := {t | AnalyticAt ℂ F (Tree.tipFeed G t)}
  have hk : K ∈ 𝓝 y := ht.tendsto.eventually ha.eventually_analyticAt
  obtain ⟨V,hv,hc,hs⟩ := compact_refine (inter_mem hj hk)
  exact ⟨V,hv,Resolved.operation (fun i => (hg i).restrict (hs.trans inter_subset_left)) hc (fun _ hx => (hs hx).2)⟩

theorem Resolved.division (hd : L.Resolved bg J D) (he : L.Resolved bg J E) (hc : IsCompact J) (hn : ∀ y ∈ J, E.centerValue y ≠ 0) :
    ∃ H, L.Resolved bg J H ∧ H.root = D.root/E.root ∧ H.centerValue = D.centerValue/E.centerValue := by
  let G := fun i : Bool => if i then D else E
  have hh (i) : L.Resolved bg J (G i) := by cases i <;> assumption
  let F := fun u : Bool → ℂ => u true / u false
  have hf (y) (hy : y ∈ J) : AnalyticAt ℂ F (Tree.tipFeed G y) := by
    rw [Tree.center_feed]
    exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) true).analyticAt _).div
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) false).analyticAt _) (hn y hy)
  refine ⟨_,Resolved.operation hh hc hf,?_,?_⟩
  · rw [Tree.operation_root]; rfl
  funext x
  rw [Tree.center_operation,comp_apply,Tree.center_feed]; rfl

theorem LocalResolved.division [LocallyCompactSpace Y] (hd : L.LocalResolved bg y D) (he : L.LocalResolved bg y E) (hn : E.centerValue y ≠ 0) :
    ∃ H, L.LocalResolved bg y H ∧ H.root = D.root/E.root ∧ H.centerValue = D.centerValue/E.centerValue := by
  have h := he.analytic_center.continuousAt.eventually_ne hn
  let J := {t | t ∈ hd.choose ∧ t ∈ he.choose ∧ E.centerValue t ≠ 0}
  have hj : J ∈ 𝓝 y := inter_mem hd.choose_spec.1 (inter_mem he.choose_spec.1 h)
  obtain ⟨V,hv,hc,hs⟩ := compact_refine hj
  obtain ⟨H,hH,hh⟩ := Resolved.division (hd.choose_spec.2.restrict (K := V) (fun _ hx => (hs hx).1))
    (he.choose_spec.2.restrict (fun _ hx => (hs hx).2.1)) hc (fun _ hx => (hs hx).2.2)
  exact ⟨H,⟨V,hv,hH⟩,hh⟩

variable [IsScalarTower ℝ ℂ Y]

theorem LocalResolved.ordinary {g : Y → ℂ} (hg : AnalyticAt ℂ g y) :
    ∃ D, L.LocalResolved bg y D ∧ D.root = g ∘ Prod.snd ∧ D.centerValue = g := by
  refine ⟨Tree.atom le_rfl 0 g,⟨_,hg.eventually_analyticAt,Resolved.atom le_rfl (fun _ hx => hx)⟩,?_,?_⟩
  · rw [Tree.atom_root]; funext x; simp [Tree.atomFn]
  simp [Tree.center_atom]

variable [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X]
  [CompleteSpace Y] {g : X → Y} {x : X}

theorem LocalResolved.mapOrd (h : L.LocalResolved bg (g x) D) (hg : AnalyticAt ℂ g x) :
    L.LocalResolved (fun i => bg i ∘ g) x (D.mapOrd g) :=
  ⟨_,hg.eventually_analyticAt.and (hg.continuousAt.tendsto.eventually h.choose_spec.1),
    h.choose_spec.2.signed.mapOrd (fun _ hx => hx.1) (fun _ hx => hx.2),h.clean.mapOrd _⟩

end Hilbert16.Flags.Layout
