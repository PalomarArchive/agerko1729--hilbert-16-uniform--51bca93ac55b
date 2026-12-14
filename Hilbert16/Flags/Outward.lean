module

public import Hilbert16.Flags.Register

@[expose] public section

/-! A side test retains the two adjacent inputs and an arbitrary
tag, such as the path anchor and the complex path parameter.
A common filter records estimates before the buffer is fixed. -/

noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags
open Transfer
variable {α β ι H : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "X" => Point n (ι → ℂ)

structure TracePoint (n : ℕ) (Y' H : Type) where
  before : Point n Y'
  after : Point n Y'
  tag : H

local notation "Ω" => TracePoint n (ι → ℂ) H
def Junction.record (j : Junction n Y) (e : j.ι → H) (x : j.ι) : Ω := ⟨j.before x,j.after x,e x⟩

namespace Layout
def TracePhase (i : Fin (n+1)) (x : Ω) := coord i x.before

structure Outward (L : Layout f l n) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (y : ι→ℝ) (H : Type := α × ℂ) where
  pool : Fin (n+1) → Filter (TracePoint n (ι→ℂ) H)
  rises : ∀ i,Tendsto (re ∘ TracePhase i) (pool i) atTop

namespace Outward
variable (S : L.Outward bg y H)
attribute [local irreducible] sampleBorder

def band (i : Fin (n+1)) := S.pool i ⊓ comap TracePoint.before (L.sampleBorder y bg i true)
lemma large (i : Fin (n+1)) : Tendsto (re ∘ TracePhase i) (S.band i) atTop :=
  (S.rises i).mono_left inf_le_left

def joint (i : Fin (n+1)) : Junction n Y :=
  ⟨Ω,S.band i,TracePhase i,S.large i,TracePoint.before,TracePoint.after⟩

def Projects (i : Fin (n+1)) (j : Junction n Y) :=
  j.phase =ᶠ[j.l] coord i ∘ j.before ∧ ∃ e : j.ι → H,Tendsto (j.record e) j.l (S.band i)

def register (E : L.Register bg y) : L.Register bg y where
  active := E.active
  edge k := E.edge k ∪ {j | ∃ i : Fin (n+1), i.val=k ∧ S.Projects i j}

lemma projects (i : Fin (n+1)) : S.Projects i (S.joint i) := ⟨.rfl,TracePoint.tag,tendsto_id⟩

lemma registered (E : L.Register bg y) (i : Fin (n+1)) : S.joint i ∈ (S.register E).edge i.val :=
  .inr ⟨i,rfl,S.projects i⟩

lemma condition {u : Set Ω} (h : u ∈ S.band i) :
    ∃ s ∈ L.sampleBorder y bg i true,∀ᶠ x in S.pool i,x.before ∈ s → x ∈ u := by
  obtain ⟨V,hV,W,hW,hVW⟩ := mem_inf_iff.mp h
  obtain ⟨s,hs,hs'⟩ := mem_comap.mp hW
  refine ⟨s,hs,?_⟩
  filter_upwards [hV] with x hx hy
  rw [hVW]
  exact ⟨hx,hs' hy⟩

variable {S}
theorem Projects.arrives {j : Junction n Y} (h : S.Projects i j) :
    Tendsto j.before j.l (L.sampleBorder y bg i true) :=
  let ⟨e,ht⟩ := h.2
  show Tendsto (TracePoint.before ∘ j.record e) _ _ from tendsto_comap_iff.mp (ht.mono_right inf_le_right)

theorem Projects.crosses {j : Junction n Y} (h : S.Projects i j) {D : Tree n Y (q+1)}
    (hd : (S.joint i).crosses D) : j.crosses D := by
  obtain ⟨he,e,ht⟩ := h
  refine (Tree.crossing_iff _ _ _).mpr fun d => ?_
  obtain ⟨C,hc⟩ := (Tree.crossing_iff _ _ _).mp hd d
  refine ⟨C,?_⟩
  change ∀ᶠ x in S.band i,‖Tree.crossingError TracePoint.before TracePoint.after (TracePhase i) D d x‖ ≤
    Real.exp (C-d*(TracePhase i x).re) at hc
  filter_upwards [he,ht.eventually hc] with x he hx
  simpa only [Tree.crossingError,Expansion.Collars.errorAt,comp_apply,Pi.sub_apply,Finset.sum_apply,Pi.mul_apply,
    Expansion.weight,TracePhase,Junction.record,he] using hx

end Outward
end Layout
end Hilbert16.Flags


