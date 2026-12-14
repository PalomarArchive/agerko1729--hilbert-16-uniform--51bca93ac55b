module

public import Hilbert16.Flags.IndividualSurvey
public import Hilbert16.Flags.Intrinsic.RegisterLimits

@[expose] public section

/-! Fixed-anchor registrations retain the actual active rows and
their individual incoming junctions. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.TestPath
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) (bg : Fin (n+1) → (ι → ℂ) → ℂ) (y : ι → ℝ)

structure FixedSet where
  a : α
  b : Fin (n+1) → ℂ → ℂ
  A : ℝ
  B : ℝ
  U : ℝ
  p : ℝ
  M : ℝ
  drift : Option ℝ
  T : L.TestPath a b A B U p drift
  X : ℕ → ℂ → Point n (ι→ℂ)
  W : Fin (n+1) → ℂ → ℂ
  hc : L.FreezeContext M y bg
  hA : M ≤ A
  hU : 2 ≤ U
  hv : ∀ i,T.moving.MasterTrial y bg i (X (i.val+1) ∘ Prod.snd)
  hw : T.moving.Similar (fun i => W i ∘ Prod.snd)

namespace FixedSet
variable {L bg y} (P : FixedSet L bg y) (i : Fin (n+1))

def inputs (q : ℕ) : ℝ × ℂ → Point n (ι→ℂ) := P.X q ∘ Prod.snd
def phases (i : Fin (n+1)) : ℝ × ℂ → ℂ := P.W i ∘ Prod.snd

def joint := P.hw.joint P.inputs i

variable [l.NeBot]
def sight := (P.hv i).sight P.hc P.hA P.hU

variable (S : Set (FixedSet L bg y))

def register : L.Register bg y where
  active i := {s | ∃ P ∈ S,s=P.sight i}
  edge q := {j | ∃ P ∈ S,∃ i : Fin (n+1),i.val=q ∧ j=P.joint i}

variable {S}

theorem accepted (h : P ∈ S) : P.T.moving.Registered P.hc P.hA P.hU P.phases P.inputs (register S) P.hv P.hw :=
  ⟨fun _ => ⟨P,h,rfl⟩,fun i => ⟨P,h,i,rfl,rfl⟩⟩

lemma fewer {R : Set (FixedSet L bg y)} (ht : S ⊆ R) : (register S).Fewer (register R) :=
  ⟨fun _ _ ⟨P,hp,he⟩ => ⟨P,ht hp,he⟩,fun _ _ ⟨P,hp,he⟩ => ⟨P,ht hp,he⟩⟩

lemma ends {J : Set (ι→ℂ)} (hb : ∀ P ∈ S,∀ᶠ x in P.T.moving.points 0 (P.T.moving.zone 0),(P.inputs 0 x).2 ∈ J) :
    (register S).EndsIn J := by
  rintro _ ⟨P,hp,i,hi,rfl⟩
  have he : i=0 := Fin.ext hi
  subst i
  exact (hb P hp).filter_mono (P.T.moving.narrow_zone 0 0)

end FixedSet
end Hilbert16.Flags.Layout.TestPath
