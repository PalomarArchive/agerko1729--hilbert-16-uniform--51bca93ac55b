module

public import Hilbert16.Flags.Deck
public import Hilbert16.Flags.Segment.Origin

@[expose] public section

/-! Restrict all targets to a common forward threshold. -/

noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}

namespace Deck
variable {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {A p ε δ : ℝ} {d k : ℕ} {i : Fin (n+1)}
local notation "Ω" => late m B
local notation "P" => D.sample bg B

variable {M : ℝ} 
local notation "X" => D.sample bg B
local notation "R" => D.stage bg B
local notation "V" => D.shift bg
local notation "b" => (fun ε t => background bg (V ε t))
local notation "b₀" => (background bg D.seed)

variable {U q R₀ : ℝ} {T : L.Roaming m A R₀ U q 0}
local notation "ℛ" => Moving.points T 0 (Moving.zone T i)

def At (D : L.Deck m ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (ε : ℝ)
    {U q : ℝ} (T : L.Roaming m A R₀ U q 0) :=
    ∀ᶠ x in m,T.a x = D.a x ∧ T.b x = background bg (D.shift bg ε 0) x


variable (D bg i T)

def view (u : β→ℂ→ι→ℂ) : L.TargetFamily (T.points 0 (T.zone i)) R₀ (Y:=ι→ℂ) :=
  ⟨D.a ∘ Prod.fst,Prod.snd,Or.inl (D.far.comp (T.anchor _ _)),(T.here 0 _).mono fun _ hx => (T.back _ _).le.trans hx.2,
    background bg u ∘ Prod.fst,uncurry u⟩

def channel (ε : ℝ) (t : ℕ) := D.view bg i T (D.shift bg ε t)
def actual (ε : ℝ) (t : ℕ) := D.point bg (D.shift bg ε t)

variable {D bg i T}
local notation "C" => D.channel bg i T
local notation "H" => D.view bg i T
local notation "S" => D.scene bg B

omit [Fintype ι] in
lemma At.origin (h : D.At bg ε T) : T.Origin i (C ε 0) :=
  ((T.anchor _ _).eventually h).mono fun _ ht => ⟨ht.1.symm,ht.2.symm,rfl⟩

lemma view_sampling {u : β→ℂ→ι→ℂ} (hm : Tendsto id ℛ Ω) (h : ((S u).reindex hm).Sampling bg y d) :
    (H u).Sampling bg y d := by
  obtain ⟨Q,K,hq,ht⟩ := h
  refine ⟨Q,K,hq,ht.pos,ht.place,ht.target,?_⟩
  exact ht.reach.mono fun _ hh => ⟨hh.target,hh.center,hh.speed⟩

omit [Fintype ι] in
lemma view_shift {u v : β→ℂ→ι→ℂ} (hm : Tendsto id ℛ Ω) (h : ((S u).reindex hm).Shift ((S v).reindex hm) d) :
    (H u).Shift (H v) d := ⟨rfl,rfl,h.speed,h.height,h.bound⟩

omit [Fintype ι] in
lemma view_compose {u v w : β→ℂ→ι→ℂ} (h : (H u).Shift (H v) d) (g : (H v).Shift (H w) d) :
    (H u).Shift (H w) d := by
  refine ⟨rfl,rfl,fun j => (g.speed j).trans (h.speed j),h.height,fun j hj => ?_⟩
  refine ((g.bound j hj).add (h.bound j hj)).congr' ?_ .rfl
  exact .of_forall fun _ => sub_add_sub_cancel _ _ _

omit [Fintype ι] in
lemma channel_reads (t : ℕ) : (C ε t).point = D.actual bg ε t :=
  funext fun x => D.scene_point bg R₀ (V ε t) x

end Deck
end Hilbert16.Flags.Layout



