module

public import Hilbert16.Insertion.Backward

@[expose] public section

/-! The forward insertion on a neighbourhood of a hit. -/

noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Insertion
open Flags
variable {α : Type} {l : Filter α} [l.NeBot] {f : Frame α} {g : Frame (α × ℝ)}

def forwardSpace (f : Frame α) (a : α × ℝ) : Submodule ℝ (α × ℝ → ℝ) where
  carrier := {z | ∃ u : Space f × ℝ → ℝ, AnalyticAt ℝ u (before f a) ∧
    ∀ x, x.1 ∈ active f → u (before f x) = z x}
  zero_mem' := ⟨0,analyticAt_const,fun _ _ => rfl⟩
  add_mem' := by
    rintro _ _ ⟨u,hu,he⟩ ⟨v,hv,hg⟩
    exact ⟨u+v,hu.add hv,fun a ha => congrArg₂ (· + ·) (he a ha) (hg a ha)⟩
  smul_mem' := by
    rintro t _ ⟨u,hu,he⟩
    exact ⟨t • u,hu.const_smul,fun a ha => congrArg (t • ·) (he a ha)⟩

namespace Addition
variable (h : Addition f g) (hf : f.Valid l) {a : α × ℝ}
include h hf

theorem formulas (ha : a ∈ active g) : ∀ z ∈ g.nodes, z ∈ forwardSpace f a := by
  refine h.forward _ ?_ ⟨Prod.snd,analyticAt_snd,fun _ _ => rfl⟩ ?_
  · intro z hz
    rw [nodes] at hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨u,hu,he⟩ := representatives hf (Submodule.subset_span hx)
    exact ⟨u ∘ Prod.fst,(hu _).comp analyticAt_fst,fun y hy => he y.1 hy⟩
  rintro z hz ⟨u,hu,he⟩
  have hp : 0 < u (before f a) := (he _ (h.active_fst ha)).symm ▸ ha z hz
  exact ⟨Real.log ∘ u,(analyticAt_log hp).comp hu,fun x hx => congrArg Real.log (he x hx)⟩

theorem forward_map (ha : a ∈ active g) :
    ∃ u : Space f × ℝ → Space g, AnalyticAt ℝ u (before f a) ∧
      ∀ x : α × ℝ, x.1 ∈ active f → u (before f x) = read g x := by
  have he (z : ↥g.nodes) := h.formulas hf ha _ z.2
  choose F hF hl using he
  let i : ↥g.free → ↥g.nodes := fun z => ⟨z,Finset.mem_union_left _ (Finset.mem_sdiff.mp z.2).1⟩
  let j : ↥g.ordinary → ↥g.nodes := fun z => ⟨z,Finset.mem_union_right _ z.2⟩
  exact ⟨fun t => (fun v => F (i v) t,fun v => F (j v) t),
    (AnalyticAt.pi fun z => hF (i z)).prod (AnalyticAt.pi fun z => hF (j z)),
    fun x hx => Prod.ext (funext fun z => hl (i z) _ hx) (funext fun z => hl (j z) _ hx)⟩

theorem admissible {k : Filter (α × ℝ)} (hg : g.Valid k) (ha : a ∈ active g)
    (ho : read f '' active f ∈ 𝓝 (read f a.1)) : before f '' active g ∈ 𝓝 (before f a) := by
  have hb : ∀ᶠ t in 𝓝 (before f a), ∀ x : α × ℝ, x.1 ∈ active f → before f x = t → x ∈ active g := by
    have he : ∀ᶠ t in 𝓝 (before f a), ∀ z ∈ g.dependent, ∀ x : α × ℝ,
        x.1 ∈ active f → before f x = t → 0 < z x := by
      apply g.dependent.eventually_all.mpr
      intro z hz
      obtain ⟨u,hu,he⟩ := h.formulas hf ha z (Finset.mem_union_left _ (hg.dep hz))
      have hp : 0 < u (before f a) := (he _ (h.active_fst ha)).symm ▸ ha z hz
      filter_upwards [hu.continuousAt.eventually (lt_mem_nhds hp)] with t ht x hx he'
      rwa [← he',he x hx] at ht
    exact he.mono fun _ hi x hx he z hz => hi z hz x hx he
  filter_upwards [hb,continuousAt_fst.eventually ho] with t hb ht
  obtain ⟨x,hx,he⟩ := ht
  have hp : before f (x,t.2) = t := Prod.ext he rfl
  exact ⟨_,hb _ hx hp,hp⟩

end Addition
end Hilbert16.Insertion
