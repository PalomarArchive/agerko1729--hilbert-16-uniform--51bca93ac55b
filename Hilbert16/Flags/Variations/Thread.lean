module

public import Hilbert16.Flags.Variations.NearPhase
public import Hilbert16.Flags.Variations.SourceSweep

@[expose] public section

/-! A smaller set of junctions can be enlarged by all sufficiently
short translations in one ordinary direction. The fields still
satisfy the original active tests. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Profile
open Transfer Complexify TrialSegment Implicit
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {y : ι→ℝ}
  {P : Profile n ι} {C R : L.Register bg y} {v : ι→ℂ} {J : Set (ι→ℂ)}
  {j k : Junction n (ι→ℂ)} {s : j.ι→ℂ}
local notation "Y" => (ι→ℂ)
local notation "X" => Point n (ι→ℂ)
local notation "𝒜" => (fun x => P.arc L bg i v (j.before x))
local notation "𝒢" => (fun x => P.swing L bg i v (j.after x))
local notation "ℰ" => (discs j.l (radiusAt i ∘ j.before))
local notation "Z" => (Complex.re ∘ j.phase)
local notation "T" => (P.motion L bg v)
attribute [local irreducible] sampleBorder

def atShift (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1)→Y→ℂ)
    (i : Fin (n+1)) (v : Y) (j : Junction n Y) (s : j.ι→ℂ) :=
  fun x => coord i (P.arc L bg i v (j.before x) (s x))

def shiftedEdge (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1)→Y→ℂ)
    (i : Fin (n+1)) (v : Y) (j : Junction n Y) (s : j.ι→ℂ)
    (h : NearPhase j.l j.phase (P.atShift L bg i v j s)) : Junction n Y where
  ι := j.ι
  l := j.l
  phase := P.atShift L bg i v j s
  large := h.large j.large
  before := fun x => P.arc L bg i v (j.before x) (s x)
  after := fun x => P.swing L bg i v (j.after x) (s x)

def thread (P : Profile n ι) (C R : L.Register bg y) (v : Y) : L.Register bg y where
  active := C.active
  edge q := R.edge q ∪ {k | ∃ (i : Fin (n+1)),i.val=q ∧ ∃ j∈R.edge q,∃ s,
    Rate j.l (Complex.re ∘ j.phase) 2 s ∧ ∃ h,k=P.shiftedEdge L bg i v j s h}

structure Threaded (P : Profile n ι) (C R : L.Register bg y) (v : Y) : Prop where
  fewer : R.Fewer C
  linked : C.Linked
  sweep : ∀ i,∀ j∈R.edge i.val,P.Sweep C i v j (discs j.l (radiusAt i ∘ j.before))

local notation "𝓦" => (P.thread C R v)
namespace Threaded
variable (h : P.Threaded C R v)
include h

theorem subset : R.Fewer 𝓦 := ⟨h.fewer.1,fun _ _ hj => .inl hj⟩

theorem width (hj : j∈R.edge i.val) (hs : Rate j.l Z 2 s) :
    ∀ᶠ x in j.l,‖s x‖ ≤ radiusAt i (j.before x) := by
  filter_upwards [hs 1 one_lt_two,(h.linked _ _ (h.fewer.2 _ hj)).1.1] with x hs hx
  simp only [comp_apply,neg_one_mul,hx] at hs
  exact hs

theorem near (hj : j∈R.edge i.val) (hs : Rate j.l Z 2 s) :
    NearPhase j.l j.phase (P.atShift L bg i v j s) := by
  obtain ⟨a,ha⟩ := (h.sweep _ _ hj).bound.2
  exact ⟨a,(discs.select (h.width hj hs)).eventually ha⟩

theorem shifted (hj : j∈R.edge i.val) (hs : Rate j.l Z 2 s) :
    P.shiftedEdge L bg i v j s (h.near hj hs) ∈ (𝓦).edge i.val :=
  .inr ⟨i,rfl,j,hj,s,hs,h.near hj hs,rfl⟩

theorem refines : (𝓦).Refines C := by
  refine ⟨(Register.Refines.refl C).1,?_⟩
  rintro _ k (hk|⟨i,rfl,j,hj,s,hs,hh,rfl⟩)
  · exact h.fewer.refines.2 _ hk
  obtain ⟨m,hm,hu⟩ := (h.sweep i j hj).edge
  refine ⟨m,hm,Junction.Refines.trans ?_ hu⟩
  exact fun _ ht => (discs.select (h.width hj hs)).eventually ht

theorem fits {D : Tree n Y q} (hD : C.panel.Fits J D) : (𝓦).panel.Fits J D :=
  ⟨hD.legal,h.refines.checked hD.checked⟩

theorem uncharged : C.panel.uncharged J q ≤ (𝓦).panel.uncharged J q := by
  rintro _ ⟨D,hD,hu,rfl⟩;exact ⟨D,h.fits hD,hu,rfl⟩

theorem valid (hp : P.valid L bg C J) : P.valid L bg 𝓦 J :=
  ⟨fun _ hq k => h.uncharged (hp.1 _ hq k),
    fun w => ⟨(hp.2 w).1,fun _ hq k => h.uncharged ((hp.2 w).2 _ hq k)⟩⟩

end Threaded
end Hilbert16.Flags.Layout.Profile
