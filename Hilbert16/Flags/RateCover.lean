module

public import Hilbert16.Flags.ModelEmbed

@[expose] public section

/-! Embeddings of ordered scales between charts. The dependent
indices can be recognized intrinsically from extension to the
zero free input. Separation on the real range forces strict ordering. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Elimination.Chart
open Flags Complexify
variable (C E : Chart)

def positive (i : Fin C.n) := 0 < C.W.Z i.rev 0

structure Cover (g : E.box.X × E.box.Y → C.box.X × C.box.Y) where
  ambient : Tendsto g E.box.nearby C.box.nearby
  goes : Tendsto g E.box.ranges C.box.ranges
  index : Fin C.n → Fin E.n
  dep : ∀ i, C.positive i → E.positive (index i)
  scale : ∀ i, C.W.Z i.rev ∘ g =ᶠ[E.box.nearby] E.W.Z (index i).rev
  ord : ComplexSpace E.box.Y → ComplexSpace C.box.Y
  analytic : AnalyticAt ℂ ord (incline E.box.Y E.box.b)
  base : ord (incline E.box.Y E.box.b) = incline C.box.Y C.box.b
  real : ∀ᶠ w in E.box.nearby, ord (incline E.box.Y w.2) = incline C.box.Y (g w).2

def Cover.refl : C.Cover C id :=
  ⟨tendsto_id,tendsto_id,id,fun _ h => h,fun _ => .rfl,id,analyticAt_id,rfl,.of_forall fun _ => rfl⟩

variable {C E} {g : E.box.X × E.box.Y → C.box.X × C.box.Y} (P : C.Cover E g)

def Cover.comp {F : Chart} {h : F.box.X × F.box.Y → E.box.X × E.box.Y} (Q : E.Cover F h) :
    C.Cover F (g ∘ h) where
  ambient := P.ambient.comp Q.ambient
  goes := P.goes.comp Q.goes
  index := Q.index ∘ P.index
  dep i hi := Q.dep _ (P.dep i hi)
  scale i := ((P.scale i).comp_tendsto Q.ambient).trans (Q.scale _)
  ord := P.ord ∘ Q.ord
  analytic := P.analytic.comp_of_eq Q.analytic Q.base
  base := (congrArg P.ord Q.base).trans P.base
  real := (Q.real.and (Q.ambient.eventually P.real)).mono fun _ h => (congrArg P.ord h.1).trans h.2

lemma strict_scales {i j : Fin C.n} (h : i < j) : ∀ᶠ w in C.box.ranges, C.W.Z i.rev w < C.W.Z j.rev w := by
  have ht := (C.W.separated C.box.b _ _ (Fin.rev_lt_rev.mpr h)).bound (by norm_num : (0:ℝ) < 1/2)
  filter_upwards [ht,(C.W.grows C.box.b j.rev).eventually_gt_atTop 0] with w ht hw
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hw] at ht
  linarith [le_abs_self (C.W.Z i.rev w)]

lemma Cover.inc : StrictMono P.index := by
  intro i j hij
  have ht : ∀ᶠ w in E.box.ranges, E.W.Z (P.index i).rev w < E.W.Z (P.index j).rev w := by
    filter_upwards [P.goes.eventually (strict_scales hij),(P.scale i).filter_mono E.box.ranges_le_nearby,
      (P.scale j).filter_mono E.box.ranges_le_nearby] with w hw hi hj
    rwa [← hi,← hj]
  have : E.box.ranges.NeBot := E.box.hits.neBot
  rcases lt_trichotomy (P.index i) (P.index j) with h|h|h
  · exact h
  · rw [h] at ht
    exact (lt_irrefl _ ht.exists.choose_spec).elim
  obtain ⟨_,ha,hb⟩ := (ht.and (strict_scales h)).exists
  exact (lt_asymm ha hb).elim

end Hilbert16.Elimination.Chart

namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination
variable {α β : Type} {B J : Box} {D : System α} {V : System β} (G : StateGraph D B) (H : StateGraph V J)

lemma positive_iff (i : Fin (D.n+1)) : G.chart.positive i ↔ D.M.dep i := by
  change 0 < D.node i.rev.rev (G.push 0) ↔ _
  rw [Fin.rev_rev]
  by_cases hi : D.M.dep i
  · rw [D.dependent hi]
    exact iff_of_true (Real.exp_pos _) hi
  rw [D.free_node hi]
  change 0 < G.free 0 (D.index hi) ↔ _
  rw [map_zero]
  exact iff_of_false (lt_irrefl _) hi

variable {G H} {g : J.X × J.Y → B.X × B.Y}

def rateMap (P : G.chart.Cover H.chart g) : D.M.RateMap V.M :=
  ⟨P.index,P.inc,fun i h => (H.positive_iff _).mp (P.dep _ ((G.positive_iff i).mpr h))⟩

lemma rateMap_matches (P : G.chart.Cover H.chart g) :
    (rateMap P).project P.ord ∘ H.pointAt (incline J.Y) Prod.snd =ᶠ[J.nearby]
      G.pointAt (incline B.Y) Prod.snd ∘ g := by
  filter_upwards [eventually_all.mpr P.scale,P.real] with w hw he
  exact Prod.ext (funext fun i => congrArg Complex.ofReal (hw i).symm) he

end Hilbert16.Insertion.StateGraph

