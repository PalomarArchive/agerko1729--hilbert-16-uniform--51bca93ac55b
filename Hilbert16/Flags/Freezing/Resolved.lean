module

public import Hilbert16.Flags.Freezing.Trim
public import Hilbert16.Flags.Freezing.Pull
public import Hilbert16.Flags.Freezing.Average
public import Hilbert16.Flags.Freezing.Analytic
public import Hilbert16.Flags.LocalResolved

@[expose] public section

/-! Resolved signed trees with a common delay and threshold
for every frozen coefficient. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {X Y I : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  (bg : Fin (n+1) → Y → ℂ) (y : Y)

structure JetResolved (J : Set Y) (D : Tree n Y (n+1)) : Prop where
  signed : L.Development bg J D
  clean : D.Clean
  frozen : ∃ k M,L.FreezingSinceTree k M bg J D le_rfl

def LocalJetResolved (D : Tree n Y (n+1)) := ∃ J ∈ 𝓝 y, L.JetResolved bg J D

variable {L bg y} {J K : Set Y} {D E : Tree n Y (n+1)} {G : I → Tree n Y (n+1)}

lemma JetResolved.resolved (h : L.JetResolved bg J D) : L.Resolved bg J D := ⟨h.signed,h.clean⟩

lemma LocalJetResolved.resolved (h : L.LocalJetResolved bg y D) : L.LocalResolved bg y D :=
  ⟨_,h.choose_spec.1,h.choose_spec.2.resolved⟩

lemma JetResolved.restrict (h : L.JetResolved bg J D) (hk : K ⊆ J) : L.JetResolved bg K D :=
  ⟨h.signed.restrict hk,h.clean,by obtain ⟨k,M,hf⟩ := h.frozen; exact ⟨k,M,hf.restrict hk⟩⟩

lemma JetResolved.analytic_center (h : L.JetResolved bg J D) : AnalyticOnNhd ℂ D.centerValue J :=
  h.resolved.analytic_center

lemma JetResolved.limit (h : L.JetResolved bg J D) (hj : J ∈ 𝓝 y) : L.CoreLimit bg y D.root D.centerValue :=
  h.resolved.limit hj

lemma LocalJetResolved.core (h : L.LocalJetResolved bg y D) : L.CoreValue bg y D.root D.centerValue :=
  h.resolved.core

theorem JetResolved.operation [Fintype I] [DecidableEq I] {F : (I → ℂ) → ℂ}
    (h : ∀ i, L.JetResolved bg J (G i)) (hc : IsCompact J) (ha : ∀ y ∈ J, AnalyticAt ℂ F (Tree.tipFeed G y)) :
    L.JetResolved bg J (Tree.operation G (fun i => (h i).clean) F) :=
  ⟨Development.operation (fun i => (h i).signed) _ hc ha,Tree.operation_clean _ _ _,
    FreezingSinceTree.apply (fun i => (h i).signed) _ (fun i => (h i).frozen) hc ha⟩

lemma JetResolved.atom [IsScalarTower ℝ ℂ Y] {e : Exponent (n+1)} (he : 0 ≤ e)
    {g : Y → ℂ} (hg : AnalyticOnNhd ℂ g J) : L.JetResolved bg J (Tree.atom le_rfl e g) :=
  ⟨Development.atom _ hg,Tree.clean_atom _ he _,0,1,(FreezingOnTree.atom one_pos _ _ hg).since 0⟩

lemma LocalJetResolved.clean (h : L.LocalJetResolved bg y D) : D.Clean := h.choose_spec.2.clean

lemma LocalJetResolved.analytic_center (h : L.LocalJetResolved bg y D) : AnalyticAt ℂ D.centerValue y :=
  h.choose_spec.2.analytic_center _ (mem_of_mem_nhds h.choose_spec.1)

lemma LocalJetResolved.common [Finite I] (h : ∀ i, L.LocalJetResolved bg y (G i)) :
    ∃ J ∈ 𝓝 y, ∀ i, L.JetResolved bg J (G i) :=
  ⟨{x | ∀ i, x ∈ (h i).choose},eventually_all.mpr (fun i => (h i).choose_spec.1),
    fun i => (h i).choose_spec.2.restrict (fun _ hu => hu i)⟩

theorem LocalJetResolved.operation [LocallyCompactSpace Y] [Fintype I] [DecidableEq I] {F : (I → ℂ) → ℂ}
    (h : ∀ i, L.LocalJetResolved bg y (G i)) (ha : AnalyticAt ℂ F (Tree.tipFeed G y)) :
    L.LocalJetResolved bg y (Tree.operation G (fun i => (h i).clean) F) := by
  obtain ⟨J,hj,hg⟩ := LocalJetResolved.common h
  have ht := (Tree.analytic_tipFeed G (fun i => (hg i).signed.legal) _ (mem_of_mem_nhds hj)).continuousAt
  let K := {t | AnalyticAt ℂ F (Tree.tipFeed G t)}
  have hk : K ∈ 𝓝 y := ht.tendsto.eventually ha.eventually_analyticAt
  obtain ⟨V,hv,hc,hs⟩ := compact_refine (inter_mem hj hk)
  exact ⟨V,hv,JetResolved.operation (fun i => (hg i).restrict (hs.trans inter_subset_left)) hc (fun _ hx => (hs hx).2)⟩

theorem JetResolved.division (hd : L.JetResolved bg J D) (he : L.JetResolved bg J E) (hc : IsCompact J) (hn : ∀ y ∈ J, E.centerValue y ≠ 0) :
    ∃ H, L.JetResolved bg J H ∧ H.root = D.root/E.root ∧ H.centerValue = D.centerValue/E.centerValue := by
  let G := fun i : Bool => if i then D else E
  have hh (i) : L.JetResolved bg J (G i) := by cases i <;> assumption
  let F := fun u : Bool → ℂ => u true / u false
  have hf (y) (hy : y ∈ J) : AnalyticAt ℂ F (Tree.tipFeed G y) := by
    rw [Tree.center_feed]
    exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) true).analyticAt _).div
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) false).analyticAt _) (hn y hy)
  refine ⟨_,JetResolved.operation hh hc hf,?_,?_⟩
  · rw [Tree.operation_root]; rfl
  funext x
  rw [Tree.center_operation,comp_apply,Tree.center_feed]; rfl

theorem LocalJetResolved.division [LocallyCompactSpace Y] (hd : L.LocalJetResolved bg y D) (he : L.LocalJetResolved bg y E) (hn : E.centerValue y ≠ 0) :
    ∃ H, L.LocalJetResolved bg y H ∧ H.root = D.root/E.root ∧ H.centerValue = D.centerValue/E.centerValue := by
  have h := he.analytic_center.continuousAt.eventually_ne hn
  let J := {t | t ∈ hd.choose ∧ t ∈ he.choose ∧ E.centerValue t ≠ 0}
  have hj : J ∈ 𝓝 y := inter_mem hd.choose_spec.1 (inter_mem he.choose_spec.1 h)
  obtain ⟨V,hv,hc,hs⟩ := compact_refine hj
  obtain ⟨H,hH,hh⟩ := JetResolved.division (hd.choose_spec.2.restrict (K := V) (fun _ hx => (hs hx).1))
    (he.choose_spec.2.restrict (fun _ hx => (hs hx).2.1)) hc (fun _ hx => (hs hx).2.2)
  exact ⟨H,⟨V,hv,hH⟩,hh⟩

variable [IsScalarTower ℝ ℂ Y]

theorem LocalJetResolved.ordinary {g : Y → ℂ} (hg : AnalyticAt ℂ g y) :
    ∃ D, L.LocalJetResolved bg y D ∧ D.root = g ∘ Prod.snd ∧ D.centerValue = g := by
  refine ⟨Tree.atom le_rfl 0 g,⟨_,hg.eventually_analyticAt,JetResolved.atom le_rfl (fun _ hx => hx)⟩,?_,?_⟩
  · rw [Tree.atom_root]; funext x; simp [Tree.atomFn]
  simp [Tree.center_atom]

variable [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X]
  [CompleteSpace Y] {g : X → Y} {x : X}

theorem LocalJetResolved.mapOrd (h : L.LocalJetResolved bg (g x) D) (hg : AnalyticAt ℂ g x) :
    L.LocalJetResolved (fun i => bg i ∘ g) x (D.mapOrd g) :=
  ⟨_,hg.eventually_analyticAt.and (hg.continuousAt.tendsto.eventually h.choose_spec.1),
    h.choose_spec.2.signed.mapOrd (fun _ hx => hx.1) (fun _ hx => hx.2),h.clean.mapOrd _,by
      obtain ⟨k,M,hf⟩ := h.choose_spec.2.frozen
      exact ⟨k,M,hf.mapOrd (fun _ hx => hx.1) (fun _ hx => hx.2)⟩⟩

end Hilbert16.Flags.Layout
