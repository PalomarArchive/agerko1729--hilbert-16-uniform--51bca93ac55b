module

public import Hilbert16.Flags.ChangeFilter
public import Hilbert16.Insertion.Scales

@[expose] public section

/-!
# Local tests over an abstract independent chart

Any anchor type can be given the topology induced by the
finite family of nodes. On the active chart their analytic
representatives then control every lift of a neighboring point.
-/

noncomputable section
open Function Filter Set Topology
open scoped Classical
namespace Hilbert16.Insertion.System
open Flags Layout Elimination
variable {α : Type} (C : System α) {y : C.box.Y}

abbrev Site := ℕ × C.box.X × C.box.Y
abbrev sample (y : C.box.Y) := (atTop : Filter ℕ) ×ˢ 𝓝 y
def around (y : C.box.Y) : Filter C.Site :=
  (C.sample y).bind fun x => map (fun v => (x.1,v)) (𝓝 (C.box.slice x))

def ordinaryAt (x : C.Site) := (x.1,x.2.2)
def resetAt (x : C.Site) := (x.2.1,C.box.y x.1)
def pick (q : Space C.f) := if h : q ∈ read C.f '' active C.f then h.choose else C.x 0
def reset (x : C.Site) := C.pick (C.resetAt x)

lemma pick_at {q : Space C.f} (h : q ∈ read C.f '' active C.f) :
    C.pick q ∈ active C.f ∧ read C.f (C.pick q) = q := by
  rw [pick,dite_eq_left h]; exact h.choose_spec

lemma map_site (y : C.box.Y) : map Prod.snd (C.around y) = (C.box.free ×ˢ 𝓝 y).bind 𝓝 := by
  rw [C.image]
  ext s
  change (∀ᶠ x in C.around y, x.2 ∈ s) ↔ ∀ᶠ x in (map C.box.slice (C.sample y)).bind 𝓝, x ∈ s
  rw [around,eventually_bind,eventually_bind]
  rfl

lemma ordinaryAround (y : C.box.Y) : Tendsto C.ordinaryAt (C.around y) (C.sample y) := by
  have h₁ : Tendsto (fun x : C.Site => x.1) (C.around y) atTop := by
    intro s hs
    change ∀ᶠ x in C.around y, x.1 ∈ s
    refine eventually_bind.mpr ?_
    filter_upwards [tendsto_fst.eventually hs] with x hx
    change ∀ᶠ v in 𝓝 (C.box.slice x), x.1 ∈ s
    exact Eventually.of_forall (fun _ => hx)
  have h₂ : Tendsto (fun x : C.Site => x.2.2) (C.around y) (𝓝 y) := by
    intro s hs
    change ∀ᶠ x in C.around y, x.2.2 ∈ s
    obtain ⟨V,hv,ho,hy⟩ := mem_nhds_iff.mp hs
    refine eventually_bind.mpr ?_
    filter_upwards [tendsto_snd.eventually (ho.mem_nhds hy)] with x hx
    change ∀ᶠ v in 𝓝 (C.box.slice x), v.2 ∈ s
    exact continuousAt_snd (mem_of_superset (ho.mem_nhds hx) hv)
  exact h₁.prodMk h₂

lemma tendsto_resetAt (y : C.box.Y) : Tendsto C.resetAt (C.around y) ((map C.F atTop).bind 𝓝) := by
  intro s hs
  have he : ∀ᶠ i in atTop, s ∈ 𝓝 (C.F i) := eventually_bind.mp hs
  change ∀ᶠ x in C.around y, C.resetAt x ∈ s
  refine eventually_bind.mpr ?_
  filter_upwards [tendsto_fst.eventually he] with x hx
  change ∀ᶠ v in 𝓝 (C.box.slice x), (v.1,C.box.y x.1) ∈ s
  have ht : ContinuousAt (fun v : Space C.f => (v.1,C.box.y x.1)) (C.box.slice x) :=
    continuousAt_fst.prodMk continuousAt_const
  exact ht hx

lemma reset_spec (y : C.box.Y) :
    ∀ᶠ x in C.around y, C.reset x ∈ active C.f ∧ read C.f (C.reset x) = C.resetAt x :=
  ((C.tendsto_resetAt y).eventually (eventually_bind.mpr C.full)).mono fun _ hx => C.pick_at hx

def values (a : α) (j : ↥C.f.nodes) := j.val a
abbrev topology : TopologicalSpace α := TopologicalSpace.induced C.values inferInstance

lemma pick_tendsto {a : α} (ha : a ∈ active C.f) (hf : read C.f '' active C.f ∈ 𝓝 (read C.f a)) :
    letI := C.topology
    Tendsto C.pick (𝓝 (read C.f a)) (𝓝 a) := by
  let _ := C.topology
  rw [nhds_induced C.values,tendsto_comap_iff]
  refine tendsto_pi_nhds.mpr fun j => ?_
  obtain ⟨u,hu,he⟩ := representatives C.M.valid (Submodule.subset_span j.2)
  have ht := (hu (read C.f a)).continuousAt.tendsto
  rw [he a ha] at ht
  refine ht.congr' ?_
  filter_upwards [hf] with z hz
  obtain ⟨hp,hq⟩ := C.pick_at hz
  exact (congrArg u hq.symm).trans (he _ hp)

theorem reset_nearby {m : Filter C.Site} (hm : m ≤ C.around y) :
    letI := C.topology
    Nearby C.f (map C.x atTop) (map C.reset m) := by
  let _ := C.topology
  refine ⟨?_,fun z hz => ?_⟩
  · have ht : Tendsto C.pick ((map C.F atTop).bind 𝓝) ((map C.x atTop).bind 𝓝) := by
      intro s hs
      change ∀ᶠ v in (map C.F atTop).bind 𝓝, C.pick v ∈ s
      refine eventually_bind.mpr ?_
      change ∀ᶠ a in map C.x atTop, ∀ᶠ v in 𝓝 (read C.f a), C.pick v ∈ s
      filter_upwards [late C.M.valid,C.full,eventually_bind.mp hs] with a ha hf h
      exact C.pick_tendsto ha hf h
    exact (ht.comp (C.tendsto_resetAt y)).mono_left hm
  have hc : Continuous C.values := continuous_induced_dom
  exact Eventually.of_forall fun a => ((continuous_apply (⟨z,hz⟩ : ↥C.f.nodes)).comp hc).continuousAt

end Hilbert16.Insertion.System
