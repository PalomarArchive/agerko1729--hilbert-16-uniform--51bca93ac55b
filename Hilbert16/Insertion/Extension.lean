module

public import Hilbert16.Insertion.Forms

@[expose] public section

/-!
# Inserting the logarithmic width on a full sequence chart

Every old node, including a dependent one, pulls back
through the *linear* projection on independent variables
to its exact new node on the entire target space.
-/

noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Insertion
open Flags Elimination
variable {α : Type}

structure Extension (D : System α) (w : ℕ → ℝ) where
  σ : ℕ → ℕ
  inc : StrictMono σ
  E : System (α × ℝ)
  add : Addition D.f E.f
  sequence : ∀ i, E.x i = (D.x (σ i),w (σ i))

theorem extension (D : System α) (w : ℕ → ℝ) : Nonempty (Extension D w) := by
  obtain ⟨σ,g,k,hs,h,⟨M⟩⟩ := extend D.M w
  have ht : Tendsto Prod.fst (map (fun i => (D.x (σ i),w (σ i))) atTop) (map D.x atTop) :=
    tendsto_map'_iff.mpr (tendsto_map.comp hs.tendsto_atTop)
  have hu := (Addition.regular h D.M.valid M.valid ht D.full).2.1
  exact ⟨σ,hs,⟨g,_,k,M,hu⟩,h,fun _ => rfl⟩

namespace Extension
variable {D : System α} {w : ℕ → ℝ} (T : Extension D w)

abbrev old := T.add.old
abbrev logWidth := T.add.logWidth T.E.M.valid
abbrev back := T.add.back T.E.M.valid
def width := Real.exp ∘ (-T.logWidth)

theorem projects : Tendsto Prod.fst (map T.E.x atTop) (map D.x atTop) := by
  rw [tendsto_map'_iff]
  refine (tendsto_map.comp T.inc.tendsto_atTop).congr' (Eventually.of_forall fun i => ?_)
  exact congrArg Prod.fst (T.sequence i).symm

theorem regular : ∀ᶠ i in atTop, Bijective (fderiv ℝ T.back (T.E.box.atHit i)) :=
  (T.add.regular D.M.valid T.E.M.valid T.projects D.full).2.2

theorem count : T.E.box.dim ≤ D.box.dim + 1 := T.add.ordinary_count D.M.valid T.E.M.valid T.projects D.full

theorem hit (i) : T.old (T.E.box.atHit i) = D.box.atHit (T.σ i) := by
  change T.add.old (read T.E.f (T.E.x i)) = read D.f (D.x (T.σ i))
  rw [T.add.project,T.sequence]

theorem base : T.add.second T.E.box.b = D.box.b := by
  have hu := (T.add.second.continuous.tendsto _).comp T.E.box.hy
  have ht : Tendsto (D.box.y ∘ T.σ) atTop (𝓝 (T.add.second T.E.box.b)) :=
    hu.congr' (Eventually.of_forall fun i => congrArg Prod.snd (T.hit i))
  exact tendsto_nhds_unique ht (D.box.hy.comp T.inc.tendsto_atTop)

theorem at_log : ∀ᶠ i in atTop, T.logWidth (T.E.box.atHit i) = w (T.σ i) := by
  filter_upwards [tendsto_map.eventually (late T.E.M.valid)] with i hi
  exact ((T.add.log_spec T.E.M.valid).2 _ hi).trans (congrArg Prod.snd (T.sequence i))

theorem log_form : T.logWidth ∈ T.E.W.forms :=
  T.E.form (T.add.log_spec T.E.M.valid) T.add.equation

theorem mono : T.E.chart.Monomial T.width := T.E.exponential (T.E.W.forms.neg_mem T.log_form)

def index (i : Fin (D.n+1)) : Fin (T.E.n+1) :=
  T.E.M.index.symm ⟨lift (D.M.scale i),T.add.scales (Finset.mem_map.mpr ⟨_,(D.M.index i).2,rfl⟩)⟩

theorem exact_node (i : Fin (D.n+1)) : D.node i ∘ T.old = T.E.node (T.index i) := by
  have hd := D.spec i
  have he := T.E.spec (T.index i)
  refine T.E.full.unique (fun z => (hd.1 _).comp (T.old.analyticAt z)) he.1 (fun a ha => ?_)
  have hb := hd.2 a.1 (T.add.active_fst ha)
  have hc := he.2 a ha
  simp only [Layout.scale,index,Equiv.apply_symm_apply] at hc
  exact hb.trans hc.symm

theorem old_monomial (a : Exponent (D.n+1)) : T.E.chart.Monomial (D.W.monomial a ∘ T.old) := by
  have hs : (D.W.charge a ∘ T.old) ∈ T.E.W.forms := by
    have he : D.W.charge a ∘ T.old = ∑ i, ofLex a i • T.E.node (T.index i.rev) := by
      funext z
      simp only [comp_apply,Scales.charge,Finset.sum_apply,Pi.smul_apply]
      exact Finset.sum_congr rfl fun i _ => congrArg (ofLex a i • ·) (congrFun (T.exact_node i.rev) z)
    rw [he]
    exact T.E.W.forms.sum_mem fun i _ => T.E.W.forms.smul_mem _ (T.E.scale_form _)
  exact T.E.exponential (T.E.W.forms.neg_mem hs)

end Extension
end Hilbert16.Insertion
