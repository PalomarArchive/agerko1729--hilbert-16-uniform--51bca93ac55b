module

public import Hilbert16.Flags.Substitute

@[expose] public section

/-!
# Formal recursion for an implicit sheet

At coefficient `a`, fill the unknown series at indices less than
`a` from the earlier recursion and use zero elsewhere. The strict
dependence theorem proves that this auxiliary extension does not
affect the computed coefficient. The recursion has no precision
parameter.
-/

noncomputable section
open Set
namespace Hilbert16.Flags.Spectrum
variable {n : ℕ} {I R : Type*} [CommRing R] (S : Spectrum n)

structure Regular (B : I → List I → Series n R) : Prop where
  supports : ∀ i w, S.On (B i w)
  constant : ∀ i, (B i []).coeff 0 = 0
  linear : ∀ i j, (B i [j]).coeff 0 = 0

def fill (f : S.M → I → R) (i : I) : Series n R := by
  classical
  refine Series.ofCoeff (fun a => if h : a ∈ S.M ∧ 0 < a then f ⟨a,h.1⟩ i else 0)
    (S.tree.mono ?_)
  intro a ha
  by_contra he
  change a ∉ S.M at he
  exact ha (by simp [he])

theorem coeff_fill (f : S.M → I → R) (i : I) (a : S.M) (ha : 0 < a.val) :
    (S.fill f i).coeff a = f a i := by
  classical
  change (if h : a.val ∈ S.M ∧ 0 < a.val then f ⟨a.val,h.1⟩ i else 0) = _
  simp [ha]

theorem fill_increment (f : S.M → I → R) (i : I) : S.Increment (S.fill f i) := by
  classical
  have H (a) (ha : (S.fill f i).coeff a ≠ 0) : a ∈ S.M ∧ 0 < a := by
    by_contra h
    apply ha
    change (if h : a ∈ S.M ∧ 0 < a then f ⟨a,h.1⟩ i else 0) = 0
    simp [h]
  exact ⟨fun _ ha => (H _ ha).1, fun _ ha =>
    Classical.byContradiction fun hn => (H _ hn).2.not_ge ha⟩

theorem Increment.outside {S : Spectrum n} {x : Series n R}
    (h : S.Increment x) {a : Exponent n} (ha : ¬(a ∈ S.M ∧ 0 < a)) : x.coeff a = 0 :=
  Classical.byContradiction fun hh => ha ⟨h.1 hh,h.2.pos hh⟩

variable [Finite I] (B : I → List I → Series n R)

def step (a : S.M) (p : ∀ b : S.M, b < a → I → R) : I → R :=
  fun i => (S.evaluate (B i) (S.fill (fun b => if h : b < a then p b h else 0))).coeff a

theorem wf : WellFounded (fun a b : S.M => a < b) := S.tree.isWF

def recursion : S.M → I → R := S.wf.fix (S.step B)

def root : I → Series n R := S.fill (S.recursion B)

theorem root_increment (i : I) : S.Increment (S.root B i) := S.fill_increment _ _

theorem root_eq (h : S.Regular B) (i : I) : S.root B i = S.evaluate (B i) (S.root B) := by
  apply Series.ext
  intro a
  have hr := S.root_increment B
  have hs := S.evaluate_increment (h.supports i) hr (h.constant i)
  by_cases ha : a ∈ S.M ∧ 0 < a
  swap
  · rw [(hr i).outside ha,hs.outside ha]
  let α : S.M := ⟨a,ha.1⟩
  let f := S.recursion B
  let g := fun b : S.M => if b < α then f b else 0
  have he : f α i = (S.evaluate (B i) (S.fill g)).coeff a :=
    congrFun (S.wf.fix_eq (S.step B) α) i
  calc
    (S.root B i).coeff a = f α i := S.coeff_fill f i α ha.2
    _ = (S.evaluate (B i) (S.fill g)).coeff a := he
    _ = _ := by
      refine S.evaluate_strict (h.supports i) (S.fill_increment g) hr (h.linear i) ?_
      intro j p hp
      by_cases hh : p ∈ S.M ∧ 0 < p
      · let β : S.M := ⟨p,hh.1⟩
        have hp' : β < α := hp
        exact (S.coeff_fill g j β hh.2).trans ((by simp [g,hp'] : g β j = f β j).trans
          (S.coeff_fill f j β hh.2).symm)
      · rw [(S.fill_increment g j).outside hh,(hr j).outside hh]

theorem root_unique (h : S.Regular B) (X : I → Series n R) (hx : ∀ i, S.Increment (X i))
    (he : ∀ i, X i = S.evaluate (B i) X) : X = S.root B := by
  have hr := S.root_increment B
  have H (a : Exponent n) (ha : a ∈ S.M) : ∀ i, (X i).coeff a = (S.root B i).coeff a := by
    refine S.tree.isWF.induction (P := fun a => ∀ i, (X i).coeff a = (S.root B i).coeff a)
      ha ?_
    intro p _ ih i
    rw [he i,S.root_eq B h i]
    refine S.evaluate_strict (h.supports i) hx hr (h.linear i) ?_
    intro j q hq
    by_cases hm : q ∈ S.M
    · exact ih q hm hq j
    · rw [(hx j).outside (fun hp => hm hp.1),(hr j).outside (fun hp => hm hp.1)]
  funext i
  apply Series.ext
  intro a
  by_cases ha : a ∈ S.M
  · exact H a ha i
  · rw [(hx i).outside (fun hp => ha hp.1),(hr i).outside (fun hp => ha hp.1)]

/-- The formal part of (7.18), after applying the inverse Jacobian. -/
theorem existsUnique_root (h : S.Regular B) :
    ∃! X : I → Series n R, (∀ i, S.Increment (X i)) ∧
      (∀ i, X i = S.evaluate (B i) X) :=
  ⟨S.root B,⟨S.root_increment B,S.root_eq B h⟩,fun X hx => S.root_unique B h X hx.1 hx.2⟩

theorem root_recursion (h : S.Regular B) (i : I) (a : Exponent n) :
    (S.root B i).coeff a = ∑ w ∈ S.words I a, (term (B i w) (S.root B) w).coeff a :=
  congrArg (fun x : Series n R => x.coeff a) (S.root_eq B h i)

end Hilbert16.Flags.Spectrum
