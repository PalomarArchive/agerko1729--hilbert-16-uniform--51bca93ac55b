module

public import Hilbert16.Flags.Intrinsic.DelaySampling
public import Hilbert16.Flags.Variations.SingleVisits

@[expose] public section

/-! At a fixed anchor one may send an entire family of
ordinary inputs to infinity. Its angular tests are also
available after an arbitrary finite delay. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) (bg : Fin (n+1) → (ι → ℂ) → ℂ) (y : ι → ℝ)
local notation "Y" => (ι → ℂ)
attribute [local irreducible] sampleBorder

structure RaySet where
  β : Type
  m : Filter β
  neBot : m.NeBot
  a : α
  A : ℝ
  B : ℝ
  U : ℝ
  p : ℝ
  M : ℝ
  drift : Option ℝ
  T : L.Moving m A B U p drift
  same : ∀ᶠ x in m,T.a x = a
  X : ℕ → β × ℂ → Point n Y
  input : Fin (n+1) → β × ℂ → Point n Y
  hc : L.FreezeContext M y bg
  hA : M ≤ A
  hU : 2 ≤ U
  tests : T.ProfileTest bg y (fun i => coord i ∘ X (i.val+1)) X input

namespace RaySet
variable {L bg y} (P : L.RaySet bg y) (i : Fin (n+1))
attribute [instance] neBot

def W := coord i ∘ P.X (i.val+1)

def delay (d : ℕ) : L.RaySet bg y :=
  {P with T := P.T.delay d,same := P.same,tests := P.tests.delay d}

def joint := P.tests.similar.joint P.X i

def trace : Outward.Traced i Y (α × ℂ) :=
  ⟨⟨_,P.T.flank i 0,P.W i,P.tests.side.large i 0,P.X (i.val+1),P.X i.val⟩,
    fun x => (P.a,x.2),.rfl⟩

def front (s : Filter (P.β × ℂ)) (hs : s ≤ P.T.flank i 0) : Junction n Y :=
  ⟨_,s,P.W i,(P.tests.side.large i 0).mono_left hs,P.X (i.val+1),P.X i.val⟩

variable [l.NeBot]
def sight := (P.tests.trial i).sight P.hc P.hA P.hU

variable (H : Set (L.RaySet bg y))

def inner : L.Register bg y where
  active i := {s | ∃ P ∈ H,s=P.sight i}
  edge q := {j | ∃ P ∈ H,∃ i : Fin (n+1),i.val=q ∧
    ∃ (s : Filter (P.β × ℂ)) (hs : s ≤ P.T.flank i 0),L.SingleBorder y bg i false (map (P.X (i.val+1)) s) ∧ j=P.front i s hs}

def cases (i : Fin (n+1)) : Set (Outward.Traced i Y (α × ℂ)) := {e | ∃ P ∈ H,e=P.trace i}
def outer : L.Outward bg y := Outward.collect (cases H)
def register := (outer H).testing (inner H)

variable {H}
lemma front_mem (h : P ∈ H) (s : Filter (P.β × ℂ)) (hs : s ≤ P.T.flank i 0)
    (ht : L.SingleBorder y bg i false (map (P.X (i.val+1)) s)) :
    P.front i s hs ∈ (register H).edge i.val :=
  ⟨.inl ⟨P,h,i,rfl,s,hs,ht,rfl⟩,i,rfl,false,ht⟩

theorem accepted (h : P ∈ H) :
    P.T.Registered P.hc P.hA P.hU P.W P.X (register H) P.tests.trial P.tests.similar :=
  ⟨fun _ => ⟨P,h,rfl⟩,fun i => P.front_mem i h _ (P.T.narrow_flank i 0) ((P.tests.trial i).narrow_single P.hc P.hU)⟩

omit [l.NeBot] in
theorem outward (h : P ∈ H) : P.T.OutwardTest (outer H) P.W P.X :=
  ⟨P.tests.trial,fun _ => .rfl,fun i => ⟨fun x => (P.a,x.2),
    Outward.enters (L:=L) (bg:=bg) (y:=y) (show P.trace i ∈ cases H i from ⟨P,h,rfl⟩)⟩⟩

theorem fewer {K : Set (L.RaySet bg y)} (h : H ⊆ K) : (register H).Fewer (register K) := by
  have he : ∀ i,cases H i ⊆ cases K i := fun _ _ ⟨P,hp,hx⟩ => ⟨P,h hp,hx⟩
  exact Outward.testing_mono (S:=outer K) (R:=outer H) (Outward.collect_mono L bg y (cases K) he)
    ⟨fun _ _ ⟨P,hp,hx⟩ => ⟨P,h hp,hx⟩,fun _ _ ⟨P,hp,hx⟩ => ⟨P,h hp,hx⟩⟩

end RaySet
end Hilbert16.Flags.Layout
