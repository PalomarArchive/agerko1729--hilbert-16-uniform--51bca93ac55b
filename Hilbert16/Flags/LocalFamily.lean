module

public import Hilbert16.Flags.FamilyGerm

@[expose] public section

/-! Local holomorphic operations at a common ordinary center. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type*} {X Y I : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  (bg : Fin (n+1) → Y → ℂ) (y : Y)

def LocalFamily (D : Tree n Y (n+1)) := ∃ J ∈ 𝓝 y, L.Family bg J D

variable {L bg y} {J : Set Y} {D E : Tree n Y (n+1)} {G : I → Tree n Y (n+1)}

lemma LocalFamily.clean (h : L.LocalFamily bg y D) : D.Clean := h.choose_spec.2.clean

lemma LocalFamily.analytic_center (h : L.LocalFamily bg y D) : AnalyticAt ℂ D.centerValue y :=
  h.choose_spec.2.analytic_center _ (mem_of_mem_nhds h.choose_spec.1)

lemma LocalFamily.ambient_limit (h : L.LocalFamily bg y D) :
    Tendsto D.root (L.ambient bg y) (𝓝 (D.centerValue y)) := h.choose_spec.2.ambient_limit h.choose_spec.1

lemma LocalFamily.ambient_analytic (h : L.LocalFamily bg y D) :
    ∀ᶠ x in L.ambient bg y, AnalyticAt ℂ D.root x := h.choose_spec.2.ambient_analytic h.choose_spec.1

lemma LocalFamily.common [Finite I] (h : ∀ i, L.LocalFamily bg y (G i)) :
    ∃ J ∈ 𝓝 y, ∀ i, L.Family bg J (G i) :=
  ⟨{x | ∀ i, x ∈ (h i).choose},eventually_all.mpr (fun i => (h i).choose_spec.1),
    fun i => (h i).choose_spec.2.restrict (fun _ hu => hu i)⟩

theorem LocalFamily.operation [Fintype I] [DecidableEq I] {F : (I → ℂ) → ℂ}
    (h : ∀ i, L.LocalFamily bg y (G i)) (ha : AnalyticAt ℂ F (Tree.tipFeed G y)) :
    L.LocalFamily bg y (Tree.operation G (fun i => (h i).clean) F) := by
  obtain ⟨J,hj,hg⟩ := LocalFamily.common h
  have ht := (Tree.analytic_tipFeed G (fun i => (hg i).tree.legal) _ (mem_of_mem_nhds hj)).continuousAt
  let K := {t | AnalyticAt ℂ F (Tree.tipFeed G t)}
  have hk : K ∈ 𝓝 y := ht.tendsto.eventually ha.eventually_analyticAt
  exact ⟨J ∩ K,inter_mem hj hk,Family.operation (fun i => (hg i).restrict inter_subset_left) (fun _ hx => hx.2)⟩

theorem Family.division (hd : L.Family bg J D) (he : L.Family bg J E) (hn : ∀ y ∈ J, E.centerValue y ≠ 0) :
    ∃ H, L.Family bg J H ∧ H.root = D.root/E.root ∧ H.centerValue = D.centerValue/E.centerValue := by
  let G := fun i : Bool => if i then D else E
  have hh (i) : L.Family bg J (G i) := by cases i <;> assumption
  let F := fun u : Bool → ℂ => u true / u false
  have hf (y) (hy : y ∈ J) : AnalyticAt ℂ F (Tree.tipFeed G y) := by
    rw [Tree.center_feed]
    exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) true).analyticAt _).div
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) false).analyticAt _) (hn y hy)
  refine ⟨_,Family.operation hh hf,?_,?_⟩
  · rw [Tree.operation_root]; rfl
  funext x
  rw [Tree.center_operation,comp_apply,Tree.center_feed]; rfl

theorem LocalFamily.division (hd : L.LocalFamily bg y D) (he : L.LocalFamily bg y E) (hn : E.centerValue y ≠ 0) :
    ∃ H, L.LocalFamily bg y H ∧ H.root = D.root/E.root ∧ H.centerValue = D.centerValue/E.centerValue := by
  have h := he.analytic_center.continuousAt.eventually_ne hn
  let J := {t | t ∈ hd.choose ∧ t ∈ he.choose ∧ E.centerValue t ≠ 0}
  have hj : J ∈ 𝓝 y := inter_mem hd.choose_spec.1 (inter_mem he.choose_spec.1 h)
  obtain ⟨H,hH,hh⟩ := Family.division (hd.choose_spec.2.restrict (K := J) (fun _ hx => hx.1))
    (he.choose_spec.2.restrict (fun _ hx => hx.2.1)) (fun _ hx => hx.2.2)
  exact ⟨H,⟨J,hj,hH⟩,hh⟩

variable [IsScalarTower ℝ ℂ Y]

theorem LocalFamily.ordinary {g : Y → ℂ} (hg : AnalyticAt ℂ g y) :
    ∃ D, L.LocalFamily bg y D ∧ D.root = g ∘ Prod.snd ∧ D.centerValue = g := by
  refine ⟨Tree.atom le_rfl 0 g,⟨_,hg.eventually_analyticAt,Family.atom le_rfl (fun _ hx => hx)⟩,?_,?_⟩
  · rw [Tree.atom_root]; funext x; simp [Tree.atomFn]
  simp [Tree.center_atom]

variable [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X]
  [CompleteSpace Y] {g : X → Y} {x : X}

theorem LocalFamily.mapOrd (h : L.LocalFamily bg (g x) D) (hg : AnalyticAt ℂ g x) :
    L.LocalFamily (fun i => bg i ∘ g) x (D.mapOrd g) :=
  ⟨_,hg.eventually_analyticAt.and (hg.continuousAt.tendsto.eventually h.choose_spec.1),
    h.choose_spec.2.mapOrd (fun _ hx => hx.1) (fun _ hx => hx.2)⟩

end Hilbert16.Flags.Layout

