module

public import Hilbert16.Interior.Library
public import Hilbert16.Continuation.Substitute

@[expose] public section

/-!
# Independent atomic arguments

Only the real exponential, analytic functions on relatively
compact argument sets with analytic extension, and the listed
independent transfer functions may occur.
-/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Bridge

abbrev space (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] : FiniteSpace :=
  {X := X}

structure Atom where
  A : FiniteSpace
  B : FiniteSpace
  box : Set A.X
  openBox : IsOpen box
  f : A.X → B.X
  extension : AnalyticOnNhd ℝ f (closure box)

namespace Atom
variable (a b : Atom)

theorem analytic : AnalyticOnNhd ℝ a.f a.box := a.extension.mono subset_closure

abbrev prod : Atom where
  A := space (a.A.X × b.A.X)
  B := space (a.B.X × b.B.X)
  box := a.box ×ˢ b.box
  openBox := a.openBox.prod b.openBox
  f z := (a.f z.1,b.f z.2)
  extension := by
    intro w hw
    have h := closure_minimal (Set.prod_mono subset_closure subset_closure)
      (isClosed_closure.prod isClosed_closure) hw
    exact ((a.extension _ h.1).comp analyticAt_fst).prod ((b.extension _ h.2).comp analyticAt_snd)

abbrev exponential : Atom :=
  ⟨space ℝ,space ℝ,Set.univ,isOpen_univ,Real.exp,fun _ _ => analyticAt_id.rexp'⟩

end Atom

inductive Allowed (T : Set Atom) : Atom → Prop
  | compact {a : Atom} (h : IsCompact (closure a.box)) : Allowed T a
  | exp : Allowed T Atom.exponential
  | transfer {a : Atom} (h : a ∈ T) : Allowed T a
  | prod {a b : Atom} : Allowed T a → Allowed T b → Allowed T (a.prod b)

theorem Allowed.mono {T S : Set Atom} {a : Atom} (h : Allowed T a) (hs : T ⊆ S) : Allowed S a := by
  induction h with
  | compact h => exact .compact h
  | exp => exact .exp
  | transfer h => exact .transfer (hs h)
  | prod _ _ h k => exact .prod h k

variable {X Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {a b : Atom} (r : b.A.X →L[ℝ] a.A.X) (s : a.A.X →L[ℝ] b.A.X)
  (t : b.B.X →L[ℝ] a.B.X) (hs : RightInverse s r)
  (hm : MapsTo r b.box a.box) (he : ∀ z ∈ b.box, t (b.f z) = a.f (r z))

include hs hm he in
theorem project_jet {g : a.A.X → Y} (hg : Jet a.f g) :
    ∃ h, JetPoly b.f (ContinuousLinearMap.id ℝ b.A.X) h ∧ ∀ z ∈ b.box, h z = g (r z) := by
  induction hg with
  | base => exact ⟨_,JetPoly.linear t (.leaf .base),he⟩
  | next h ih =>
    obtain ⟨g,hg,hge⟩ := ih
    obtain ⟨G,hG,hd⟩ := hg.derivative b.analytic
    refine ⟨_,hG.clmComp (.const s),fun z hz => ?_⟩
    have hg' := (h.analytic a.analytic _ (hm hz)).differentiableAt.hasFDerivAt.comp z r.hasFDerivAt
    have hval := (hd _ hz).unique (hg'.congr_of_eventuallyEq ((b.openBox.eventually_mem hz).mono fun x hx => hge x hx))
    apply ContinuousLinearMap.ext
    intro w
    simp only [ContinuousLinearMap.comp_apply,hval,hs w]

include hs hm he in
theorem project_poly {q : X →L[ℝ] b.A.X} {g : X → Y} (hg : JetPoly a.f (r.comp q) g) :
    ∃ h, JetPoly b.f q h ∧ EqOn h g (q ⁻¹' b.box) := by
  induction hg with
  | leaf hj =>
    obtain ⟨g,hg,hge⟩ := project_jet r s t hs hm he hj
    exact ⟨_,hg.pull q,fun _ h => hge _ h⟩
  | const c => exact ⟨_,.const c,fun _ _ => rfl⟩
  | var => exact ⟨_,.var,fun _ _ => rfl⟩
  | linear u _ h =>
    obtain ⟨_,h,hh⟩ := h
    exact ⟨_,h.linear u,fun _ hx => congrArg u (hh hx)⟩
  | add _ _ h k =>
    obtain ⟨_,h,hh⟩ := h
    obtain ⟨_,k,hk⟩ := k
    exact ⟨_,h.add k,fun _ hx => congrArg₂ (·+·) (hh hx) (hk hx)⟩
  | bilin u _ _ h k =>
    obtain ⟨_,h,hh⟩ := h
    obtain ⟨_,k,hk⟩ := k
    exact ⟨_,h.bilin u k,fun _ hx => congrArg₂ (fun x y => u x y) (hh hx) (hk hx)⟩

end Hilbert16.Interior.Bridge

