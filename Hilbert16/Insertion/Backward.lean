module

public import Hilbert16.Insertion.Coordinates

@[expose] public section

/-! Analytic recovery of the old independent coordinates and the new log-width. -/

noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Insertion
open Flags
variable {α : Type} {l : Filter (α × ℝ)} {f : Frame α} {g : Frame (α × ℝ)}

def before (f : Frame α) (a : α × ℝ) := (read f a.1,a.2)

abbrev Addition (f : Frame α) (g : Frame (α × ℝ)) := (product f).Extends g Prod.snd

namespace Addition
variable (h : Addition f g)

def oldX (i : ↥f.free) : ↥g.free :=
  ⟨lift i.val,h.free (by rw [free]; exact Finset.mem_map.mpr ⟨_,i.2,rfl⟩)⟩

def oldY (i : ↥f.ordinary) : ↥g.ordinary := ⟨lift i.val,h.ordinary (Finset.mem_map.mpr ⟨_,i.2,rfl⟩)⟩

def first : X g →L[ℝ] X f := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (h.oldX i)
def second : Y g →L[ℝ] Y f := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (h.oldY i)

def old : Space g →L[ℝ] Space f :=
  (h.first.comp (ContinuousLinearMap.fst _ _ _)).prod (h.second.comp (ContinuousLinearMap.snd _ _ _))

theorem project (a : α × ℝ) : h.old (read g a) = read f a.1 := rfl

include h in
theorem active_fst {a : α × ℝ} (ha : a ∈ active g) : a.1 ∈ active f :=
  fun z hz => ha (lift z) (h.dependent (Finset.mem_map.mpr ⟨_,hz,rfl⟩))

variable [l.NeBot] (hg : g.Valid l)

def logWidth : Space g → ℝ := Classical.choose (representatives hg h.equation)

theorem log_spec : Represents g Prod.snd (h.logWidth hg) := Classical.choose_spec (representatives hg h.equation)

def back (u : Space g) := (h.old u,h.logWidth hg u)

theorem analytic (u : Space g) : AnalyticAt ℝ (h.back hg) u :=
  (h.old.analyticAt _).prod ((h.log_spec hg).1 _)

theorem recover {a : α × ℝ} (ha : a ∈ active g) : h.back hg (read g a) = before f a :=
  Prod.ext rfl ((h.log_spec hg).2 a ha)

include h hg in
theorem count {k : Filter α} [k.NeBot] (hf : f.Valid k) :
    Module.finrank ℝ (Space g) ≤ Module.finrank ℝ (Space f × ℝ) := by
  rw [dim hg,Module.finrank_prod,dim hf,Module.finrank_self]
  simpa only [coords,Finset.card_map] using Frame.Extends.count h

end Addition
end Hilbert16.Insertion
