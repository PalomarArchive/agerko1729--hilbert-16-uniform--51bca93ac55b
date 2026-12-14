module

public import Hilbert16.Insertion.Restriction
public import Hilbert16.Flags.RegularField
public import Hilbert16.Flags.AnalyticRead
public import Hilbert16.Elimination.Skeleton

@[expose] public section

/-! The signed algebra of an elimination language is intrinsic to the
chart. Graphs witness validity of the analytic and asymptotic calculus. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Flags Elimination

structure GraphRules where
  algebra : (B : Chart) → Subring B.Scalar
  good : ∀ {α D B}, StateGraph (α := α) D B → Prop
  subseq : ∀ {α D B} (G : StateGraph (α := α) D B), good G →
    ∀ σ hs, good (G.sub σ hs) ∧ algebra (G.sub σ hs).chart = algebra G.chart
  ordinary : ∀ {α D B} (G : StateGraph (α := α) D B), good G →
    ∀ {g : B.Y → ℝ}, AnalyticAt ℝ g B.b → g ∘ Prod.snd ∈ algebra G.chart
  analytic : ∀ {α D B} (G : StateGraph (α := α) D B), good G →
    ∀ {F}, F ∈ algebra G.chart → ∀ᶠ x in B.ranges, AnalyticAt ℝ F x
  jet : ∀ {α D B} (G : StateGraph (α := α) D B), good G →
    ∀ {F}, F ∈ algebra G.chart → ∀ k v, Scales.jet F k v ∈ algebra G.chart
  normalize : ∀ {α D B} (G : StateGraph (α := α) D B), good G →
    ∀ {F}, F ∈ algebra G.chart → ∀ a, G.W.normalize a F ∈ algebra G.chart
  order : ∀ {α D B} (G : StateGraph (α := α) D B), good G →
    ∀ {F}, F ∈ algebra G.chart → F =ᶠ[B.nearby] 0 ∨ Nonempty (G.W.First F)
  lower : ∀ {α D B} (G : StateGraph (α := α) D B), good G →
    ∀ {F}, F ∈ algebra G.chart → ∀ {A : B.Axis} {m} (C : A.Contacts F m),
      ∃ H : StateGraph D A.rest, good H ∧ H.c = G.c ∧
        H.push =ᶠ[A.rest.nearby] G.push ∘ StateGraph.embed C ∧
        ∀ f ∈ algebra G.chart, f ∘ StateGraph.embed C ∈ algebra H.chart

namespace GraphRules
variable (K : GraphRules)

inductive Signed : (B : Chart) → B.Scalar → Prop
  | intro {α D B} (G : StateGraph (α := α) D B) (h : K.good G) {F : B.Scalar}
      (hf : F ∈ K.algebra G.chart) : Signed G.chart F

inductive Placed : ∀ {B F A m}, Site B F A m → Prop
  | intro {α D B} (G : StateGraph (α := α) D B) (hg : K.good G) {F : B.Scalar}
      (hf : F ∈ K.algebra G.chart) {A : B.Axis} {m} (C : A.Contacts F m)
      (H : StateGraph D A.rest) (hh : K.good H) (hc : H.c = G.c)
      (he : H.push =ᶠ[A.rest.nearby] G.push ∘ StateGraph.embed C)
      (pull : ∀ f ∈ K.algebra G.chart, f ∘ StateGraph.embed C ∈ K.algebra H.chart) :
      Placed (⟨C,_,H.W⟩ : Site G.chart F A m)

variable {K} {B : Chart} {F : B.Scalar} {A : B.box.Axis} {m : ℕ} {S : Site B F A m}

lemma Signed.mem (h : K.Signed B F) : F ∈ K.algebra B := by cases h; assumption

lemma Signed.admits (h : K.Signed B F) : Admits B := by
  cases h with
  | intro G _ _ => exact G.admits

lemma Signed.sub (h : K.Signed B F) (σ : ℕ → ℕ) (hs : StrictMono σ) : K.Signed (B.sub σ hs) F := by
  cases h with
  | intro G hg hf =>
    obtain ⟨hh,he⟩ := K.subseq G hg σ hs
    exact Signed.intro (G.sub σ hs) hh (by rw [he]; exact hf)

lemma Placed.sub (h : K.Placed S) (σ : ℕ → ℕ) (hs : StrictMono σ) : K.Placed (S.sub σ hs) := by
  cases h with
  | @intro α D B G hg F hf A m C H hh hc he pull =>
    obtain ⟨hg',hG⟩ := K.subseq G hg σ hs
    obtain ⟨hh',hH⟩ := K.subseq H hh σ hs
    refine Placed.intro (G.sub σ hs) hg' (by rw [hG]; exact hf) (A := A.sub σ hs) C
      (H.sub σ hs) hh' hc he ?_
    change ∀ (f : B.Scalar), f ∈ K.algebra (G.sub σ hs).chart → f ∘ StateGraph.embed (A := A) C ∈ K.algebra (H.sub σ hs).chart
    rw [hG,hH]
    exact pull

lemma Signed.normalize (h : K.Signed B F) (a : Exponent B.n) : K.Signed B (B.W.normalize a F) := by
  cases h with
  | intro G hg hf => exact Signed.intro G hg (K.normalize G hg hf a)

lemma Signed.order (h : K.Signed B F) : F =ᶠ[B.box.nearby] 0 ∨ Nonempty (B.W.First F) := by
  cases h with
  | intro G hg hf => exact K.order G hg hf

lemma Signed.asymptotic (h : K.Signed B F) : B.W.Asymptotic F := by
  rcases h.order with hz|he
  · left
    filter_upwards [Box.ordinary_near (hz.filter_mono B.box.ranges_le_nearby)] with y hy
    exact tendsto_const_nhds.congr' (hy.mono fun _ hx => hx.symm)
  exact Or.inr he

lemma Signed.differentiated (h : K.Signed B F) : B.W.Differentiated F := by
  cases h with
  | intro G hg hf =>
    refine ⟨K.analytic G hg hf,fun g ha k v => ?_⟩
    have hh := (K.algebra G.chart).sub_mem (K.jet G hg hf k v) (K.ordinary G hg (axial_analytic ha k v))
    exact (Signed.intro G hg hh).asymptotic

end GraphRules
end Hilbert16.Insertion




