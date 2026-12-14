module

public import Hilbert16.Flags.Intrinsic.Protocol
public import Hilbert16.Flags.Intrinsic.Velocity

@[expose] public section

/-! A presentation on every enlargement can be replayed on
every enlargement of a scalar restriction. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Elimination Flags Box.GermRing
variable {α β : Type} {B J : Box} {D : System α} {E : System β}
  {G : StateGraph D B} {A : B.Axis} {u : A.rest.Scalar} {H : StateGraph D A.rest}
  {I : StateGraph E J} (V : H.Enlarges I) {K : B.Scalar}

lemma Enlarges.Restoration.pivot (T : V.Restoration G) (h : G.Restricts u H)
    (k : A.RootGraph K u) (hK : ∀ᶠ x in B.ranges,AnalyticAt ℝ K x) :
    I.RealPivot (Enlarges.parameter A) T.top (K ∘ V.trial) (u ∘ V.old) where
  free := T.free.symm
  center := T.same.symm
  state := T.section_state V h k
  limit := k.limit.comp V.goes
  analytic := (V.goes.eventually k.analytic).mono fun _ hu => hu.comp (V.old_affine.analytic _)
  zero := k.zero.comp_tendsto V.ambient
  base := k.base.comp V.trial_goes
  simple := V.trial_simple k hK

namespace Protocol
variable (F : Protocol)

def Replays (G : StateGraph D B) :=
  ∀ {γ : Type} {T : System γ} {C : Box} {I : StateGraph T C} (P : G.Enlarges I),
    ∃ R,F.valid I R ∧ P.Receives R

lemma receives {P : G.Enlarges I} {R : J.GermRing} (h : F.valid I R)
    (hs : ∀ f ∈ G.seeds,f ∘ P.old ∈ R.ring) : P.Receives R :=
  ⟨F.operates h,F.ordinary h,F.power h,hs⟩

variable {F} (h : F.Replays G)
include h

theorem Replays.report : G.Reports G.chart.generated := by
  obtain ⟨R,hr,hp⟩ := h (Enlarges.self G)
  exact fun {_} hf => F.report hr (hp.pull hf)

lemma Replays.change (P : G.Enlarges I) (hs : ∀ f ∈ I.seeds,∃ g ∈ G.seeds,g ∘ P.old = f) :
    F.Replays I := by
  intro γ T C H V
  obtain ⟨R,hr,hp⟩ := h (P.append V)
  refine ⟨R,hr,F.receives hr ?_⟩
  rintro f hf
  obtain ⟨g,hg,rfl⟩ := hs _ hf
  exact hp.seeds _ hg

theorem Replays.restrict (v : G.Restricts u H) (k : A.RootGraph K u) (hK : K ∈ G.chart.generated.full) :
    F.Replays H := by
  intro γ T C I V
  obtain ⟨S⟩ := V.restoration v
  obtain ⟨R,hr,hp⟩ := h S.larger
  have hk := hp.pull hK
  rw [S.projects] at hk
  have hd := S.pivot V v k ((Box.GermRing.analytic hK).filter_mono B.ranges_le_nearby)
  obtain ⟨Q,hq,hu⟩ := F.solve hd hr hk
  refine ⟨Q,hq,F.receives hq ?_⟩
  rw [v.seeds]
  rintro _ ⟨f,hf,rfl⟩
  have he := hp.pull hf
  rw [S.projects] at he
  exact hu _ he

end Protocol
end Hilbert16.Insertion.StateGraph
