module

public import Hilbert16.Interior.SceneConstant

@[expose] public section

/-! # Collecting a fixed analytic terminal over a tested scalar chart -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Dulac

variable {d : ℕ} {U : Generic (RegularField d)} {t z : Point (RegularField d) → ℝ} {b : Bool}

structure LocalFrame (U : Generic (RegularField d)) (t z : Point (RegularField d) → ℝ) (b : Bool) : Prop where
  clock : Realized U t
  state : Realized U z
  vertical : ∀ᶠ x in U.tested, (x.1.V x.2).1 ≠ 0
  inc : ∀ᶠ x in U.tested, 0 < speed t x (oriented b x.1.V x.2)
  cross : ∀ᶠ x in U.tested, transverse t z x

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

structure OnFrame (t z : Point (RegularField d) → ℝ) (D : Frame P) (p : P) (a : RegularField d)
    (S : Set Plane) : Prop where
  time : ∀ x ∈ S, D.time p x = t (a,x)
  state : ∀ x ∈ S, D.state p x = z (a,x)
  dt : ∀ x ∈ S, ∀ v, fderiv ℝ (D.time p) x v = speed t (a,x) v
  dz : ∀ x ∈ S, ∀ v, fderiv ℝ (D.state p) x v = speed z (a,x) v

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]

theorem LocalFrame.cover {M : Set Bridge.Atom} (H : LocalFrame U t z b) (q : RegularField d → Q) {ok : Point (RegularField d) → Prop}
    (he : ∀ᶠ x in U.tested, ok x)
    (ht : ∀ (P : FiniteSpace) (D : Frame P.X) (g : P.X →L[ℝ] Q), Bridge.Framed D →
      ∃ T : Terminal P.X, Bridge.WrittenEntry M T.entry ∧
      ∀ a p S, g p = q a → D.Regular p (oriented b a.V) S → OnFrame t z D p a S →
      (∀ x ∈ S, ok (a,x)) → ∀ x y, Surface.Runs (oriented b a.V) S x y →
        T.entry.test p (oriented b a.V) S x y) : coveredOn M U := by
  obtain ⟨A⟩ := H.clock.pair H.state
  obtain ⟨I,hi⟩ := U.patch (H.vertical.and (A.exactAt.and (H.inc.and (H.cross.and he))))
  let W := A.param.X × Q
  refine ⟨I.test,I.decides,I.supports,⟨pack W,fun a => (A.pick a,q a),
    fun a x hx => (hi a x (interior_subset hx)).1,fun P g => ?_⟩⟩
  let k : P.X →L[ℝ] A.param.X := (ContinuousLinearMap.fst ℝ _ _).comp g
  let l : P.X →L[ℝ] Q := (ContinuousLinearMap.snd ℝ _ _).comp g
  obtain ⟨T,hw,hT⟩ := ht P (A.frame k) l (A.framed k)
  refine ⟨1,fun _ => T,fun _ => hw,fun a p hp x y hr => ?_⟩
  let J := interior (region I.test a)
  have hk : k p = A.pick a := congrArg Prod.fst hp
  have hl : l p = q a := congrArg Prod.snd hp
  have hj := fun u (hu : u ∈ J) => (hi a u (interior_subset hu)).2
  have he (u) (hu : u ∈ J) : A.agrees (a,u) := (hj u hu).1
  have hR : (A.frame k).Regular p (oriented b a.V) J :=
    A.regular k hk isOpen_interior he (fun u _ => analytic_oriented a b u)
      (fun u hu => (hj u hu).2.1) (fun u hu => (hj u hu).2.2.1)
  have hF : OnFrame t z (A.frame k) p a J :=
    ⟨fun u hu => (A.matched k hk (he u hu)).2.1,fun u hu => (A.matched k hk (he u hu)).2.2,
      fun _ hu v => (A.derivative k hk isOpen_interior he hu v).1,
      fun _ hu v => (A.derivative k hk isOpen_interior he hu v).2⟩
  have h := hT a p J hl hR hF (fun u hu => (hj u hu).2.2.2)
  refine ⟨J,Subset.rfl,0,?_⟩
  cases b
  · exact .inr (h y x (Assembly.reverse_run hr))
  exact .inl (h x y hr)

theorem orient_speed {x : Point (RegularField d)} {u : ℝ}
    (h : speed z x (x.1.V x.2) = u*speed t x (x.1.V x.2)) (b : Bool) :
    speed z x (oriented b x.1.V x.2) = u*speed t x (oriented b x.1.V x.2) := by
  cases b
  · simp [oriented,speed_neg,h]
  exact h

end Hilbert16.Interior.Scene
