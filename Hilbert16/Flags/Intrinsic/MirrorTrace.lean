module

public import Hilbert16.Flags.Intrinsic.MirrorDeck
public import Hilbert16.Flags.Intrinsic.MirrorBorder
public import Hilbert16.Flags.OutwardSamples

@[expose] public section

/-! Transfer of reflected junctions and recorded side inputs. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags
open Transfer Layout Complexify
variable {α β ι : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n d k : ℕ}
  {L : Layout f l n} {A B M p : ℝ} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
  {i : Fin (n+1)} {e g : Junction n (ι→ℂ)}
attribute [local irreducible] sampleBorder

structure Junction.MapsReflection (e g : Junction n (ι→ℂ)) (v : e.ι → g.ι) : Prop where
  goes : Tendsto v e.l g.l
  before : g.before ∘ v =ᶠ[e.l] star ∘ e.before
  after : g.after ∘ v =ᶠ[e.l] star ∘ e.after
  phase : g.phase ∘ v =ᶠ[e.l] conj ∘ e.phase

lemma Junction.MapsReflection.refines {v : e.ι → g.ι} (h : e.MapsReflection g v) : e.reflect.Refines g := by
  intro S hS
  change ∀ᶠ x in g.l,(g.phase x,g.before x,g.after x) ∈ S at hS
  change ∀ᶠ x in e.l,(conj (e.phase x),star (e.before x),star (e.after x)) ∈ S
  filter_upwards [h.goes.eventually hS,h.before,h.after,h.phase] with x hx hb ha hp
  simp only [comp_apply] at hb ha hp
  rwa [hp,hb,ha] at hx

def TracePoint.reflect (x : TracePoint n (ι→ℂ) (α × ℂ)) : TracePoint n (ι→ℂ) (α × ℂ) :=
  ⟨star x.before,star x.after,reflectArg x.tag⟩

namespace Layout.Outward
variable {K : ∀ i : Fin (n+1),Set (Traced i (ι→ℂ) (α × ℂ))}
local notation "Φ" => Traced i (ι→ℂ) (α × ℂ)

def Traced.Copies (e g : Φ) :=
  ∃ v : e.j.ι → g.j.ι,e.j.MapsReflection g.j v ∧ g.tag ∘ v =ᶠ[e.j.l] reflectArg ∘ e.tag

theorem reflect_gather (hh : ∀ e ∈ K i,∃ g ∈ K i,e.Copies g) :
    Tendsto TracePoint.reflect (gather K i) (gather K i) := by
  intro S hS
  refine (gathered K).mpr fun e he => ?_
  obtain ⟨g,hg,v,hv,ht⟩ := hh e he
  filter_upwards [hv.goes.eventually ((gathered K).mp hS g hg),hv.before,hv.after,ht] with x hx hb ha ht
  simp only [comp_apply] at hb ha ht
  change TracePoint.mk (g.j.before (v x)) (g.j.after (v x)) (g.tag (v x)) ∈ S at hx
  rw [hb,ha,ht] at hx
  exact hx

variable [Fintype ι] {R : L.Outward bg y}
theorem Projects.reflect (h : R.Projects i e) (hp : Tendsto TracePoint.reflect (R.pool i) (R.pool i))
    (hs : ∀ᶠ u in 𝓝 (lift y),∀ j,L.dep j → bg j (star u)=star (bg j u)) : R.Projects i e.reflect := by
  obtain ⟨t,ht⟩ := h.2
  refine ⟨h.1.fun_comp conj,reflectArg ∘ t,tendsto_inf.mpr ⟨hp.comp (ht.mono_right inf_le_left),?_⟩⟩
  exact tendsto_comap_iff.mpr ((sampleBorder_reflect hs i true).comp h.arrives)

end Layout.Outward
end Hilbert16.Flags
