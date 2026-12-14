module

public import Hilbert16.Elimination.Records

@[expose] public section

/-!
# Centre calls with their own independent variables

The ordinary contact equations and their root balls survive
passage to a subsequence. The numerical floor belongs to
the caller and is separate from the independent variables.
-/

noncomputable section
open Set Filter Function Topology
namespace Hilbert16.Elimination
open Box

abbrev Box.Axis.sub {B : Box} (A : B.Axis) (σ : ℕ → ℕ) (h : StrictMono σ) : (B.sub σ h).Axis :=
  ⟨A.E,A.e,A.origin⟩

variable {B : Chart} {F : B.Scalar} {A : B.box.Axis} {m : ℕ}

structure Site (B : Chart) (F : B.Scalar) (A : B.box.Axis) (m : ℕ) where
  C : A.Contacts F m
  n : ℕ
  W : Scales A.rest n

namespace Site
variable (S : Site B F A m)

abbrev lower : Chart := ⟨A.rest,S.n,S.W⟩
def mass := S.lower.values S.C.H
def w (_S : Site B F A m) := A.w F m
def along := S.C.along A.rest.hits A.z_limit

theorem along_field : S.along.field = B.values F := by
  funext i
  exact congrArg F (Prod.ext rfl (A.read_coords _))

abbrev sub (σ : ℕ → ℕ) (hs : StrictMono σ) : Site (B.sub σ hs) F (A.sub σ hs) m :=
  ⟨S.C,S.n,⟨S.W.Z,S.W.grows,S.W.separated,S.W.seeds⟩⟩

variable {L : HitFloor}

def floor (hw : L.Visible S.w) : HitFloor :=
  ⟨fun i => |S.w i|,hw.nonzero.mono fun _ hi => abs_pos.mpr hi,
    by simpa only [abs_zero,w] using (Axis.w_limit S.C).abs⟩

theorem visible_floor (hw : L.Visible S.w) : L.Visible (S.floor hw).r :=
  hw.of_le (Eventually.of_forall fun i => by simp [floor])

theorem floor_w (hw : L.Visible S.w) : (S.floor hw).Visible S.w :=
  ⟨1,1,one_pos,Eventually.of_forall fun i => by simp [floor]⟩

/-- The possibilities for the centre and the transverse
coordinate after two binary numerical classifications. -/
inductive Position (S : Site B F A m) (L : HitFloor) : Prop
  | wide (h : L.Visible S.mass)
      (control : L.Negligible S.w ∨ ∃ hw : L.Visible S.w, (S.floor hw).Visible S.mass)
  | narrow (h : L.Visible S.w) (k : (S.floor h).Negligible S.mass)
  | coarse (h : L.Negligible S.w) (k : L.Negligible S.mass)

theorem position (L : HitFloor) :
    ∃ (σ : ℕ → ℕ) (hs : StrictMono σ), (S.sub σ hs).Position (L.pull hs.tendsto_atTop) := by
  obtain ⟨σ,hs,h⟩ := L.classify S.w
  let T := S.sub σ hs
  let R := L.pull hs.tendsto_atTop
  rcases h with h | h
  · have hw : R.Visible T.w := h
    obtain ⟨τ,ht,k⟩ := (T.floor hw).classify T.mass
    refine ⟨σ ∘ τ,hs.comp ht,?_⟩
    rcases k with k | k
    · exact .wide (k.transfer ((T.visible_floor hw).pull ht.tendsto_atTop))
        (.inr ⟨hw.pull ht.tendsto_atTop,k⟩)
    exact .narrow (hw.pull ht.tendsto_atTop) k
  obtain ⟨τ,ht,k⟩ := R.classify T.mass
  refine ⟨σ ∘ τ,hs.comp ht,?_⟩
  rcases k with k | k
  · exact .wide k (.inl (h.pull ht.tendsto_atTop))
  exact .coarse (h.pull ht.tendsto_atTop) k

theorem narrow_visible (hw : L.Visible S.w) (hc : (S.floor hw).Negligible S.mass) :
    L.Visible (B.values F) := by
  rw [← S.along_field]
  exact S.along.visible_of_dominant hw (hc.div ((S.floor_w hw).pow _)).zero

theorem coarse_negligible (hw : L.Negligible S.w) (hc : L.Negligible S.mass) :
    L.Negligible (B.values F) := by
  rw [← S.along_field]
  exact S.along.negligible hw hc

end Site
end Hilbert16.Elimination
