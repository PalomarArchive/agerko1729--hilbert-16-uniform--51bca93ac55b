module

public import Hilbert16.Interior.LinkFeedMap

@[expose] public section

/-! # Vectors of bounded stages in an independent argument displacement -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Links
open Elimination Insertion Flags Flags.Layout Flags.Complexify Transfer
variable {n : ℕ} {z : ℕ → Fin n → ℝ} (C : Flagged z)
  {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] [NormedSpace ℝ Z] [IsScalarTower ℝ ℂ Z]
  (q : (Fin n → ℝ) →L[ℝ] X) (D : RealForm Y Z)

def Packet (f : X → Y) :=
  ∃ F : FramePoint C X → Z, ∃ g : Ordinary C X → Z,
    C.layout.UniformMap (center C X) F g ∧
    ∀ᶠ u in near C X, F (eval C u.1 u.2) = D.toC (f (arg C q u))

variable {C q D} {f : X → Y}

theorem Packet.congr {g : X → Y} (h : Packet C q D f)
    (he : f ∘ arg C q =ᶠ[near C X] g ∘ arg C q) : Packet C q D g := by
  obtain ⟨F,G,h,hh⟩ := h
  exact ⟨F,G,h,(hh.and he).mono fun _ h => h.1.trans (congrArg D.toC h.2)⟩

theorem Step.packet {s : X → ℝ} (h : Step C q s) : Packet C q RealForm.scalar s := by
  obtain ⟨F,g,h,he⟩ := h
  exact ⟨F,g,h.toMap,he⟩

theorem Packet.scalar {s : X → ℝ} (h : Packet C q RealForm.scalar s) : Step C q s := by
  obtain ⟨F,g,h,he⟩ := h
  exact ⟨F,g,h.scalar,he⟩

theorem Packet.pi {I : Type} [Fintype I] [DecidableEq I] {s : X → I → ℝ}
    (h : ∀ i, Step C q (fun x => s x i)) : Packet C q (RealForm.scalar.pi I) s := by
  choose F g hf he using h
  exact ⟨fun x i => F i x,fun x i => g i x,UniformMap.pi hf,(eventually_all.mpr he).mono fun _ h => funext h⟩

theorem Key.packet {k : X →L[ℝ] Y} (A : Key C q k D) : Packet C q D k :=
  ⟨A.map ∘ Prod.snd,A.map,fun p => Flags.Layout.UniformAction.ordinary ((p.analyticAt _).comp A.hol),Eventually.of_forall A.same⟩

theorem Packet.linear [FiniteDimensional ℝ Y] (k : X →L[ℝ] Y) {M : ℝ}
    (h : ∀ᶠ i in atTop, ‖k (hits C q i)‖ ≤ M) : Packet C q D k := (key C q k D h).some.packet

variable {Y' Z' : Type} [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
  [NormedAddCommGroup Z'] [NormedSpace ℂ Z'] [NormedSpace ℝ Z'] [IsScalarTower ℝ ℂ Z']
  {D' : RealForm Y' Z'} {f' : X → Y'}

theorem Packet.prod (h : Packet C q D f) (h' : Packet C q D' f') :
    Packet C q (D.prod D') (fun x => (f x,f' x)) := by
  obtain ⟨F,g,ha,he⟩ := h
  obtain ⟨G,k,hb,he'⟩ := h'
  let A := ContinuousLinearMap.inl ℂ Z Z'
  let B := -ContinuousLinearMap.inr ℂ Z Z'
  have h₁ : C.layout.UniformMap (center C X) (A ∘ F) (A ∘ g) := fun p => ha (p.comp A)
  have h₂ : C.layout.UniformMap (center C X) (B ∘ G) (B ∘ k) := fun p => hb (p.comp B)
  refine ⟨_,_,h₁.sub h₂,?_⟩
  filter_upwards [he,he'] with u hu hv
  change (F (eval C u.1 u.2),0) - -(0,G (eval C u.1 u.2)) = _
  rw [hu,hv,sub_neg_eq_add]
  exact Prod.ext (add_zero _) (zero_add _)

end Hilbert16.Interior.Links
