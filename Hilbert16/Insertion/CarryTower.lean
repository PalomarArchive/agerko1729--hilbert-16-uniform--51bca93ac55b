module

public import Hilbert16.Insertion.CarrySlots

@[expose] public section

/-! Compose the transported programs in the order of the
old independent width insertions. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {α β γ : Type} {D : System α} {E : System β} {F : System γ}
  {B : Box} {I : D.Copy} {S : Slots D E} {K : GraphRules}
  {U : Set (Space E.f → ℝ)} {G : StateGraph I.sys B} {p : ℕ → Space E.f}

namespace Slots
variable {T : Slots E F} {V : Set (Space F.f → ℝ)}

theorem Transferable.append (h : S.Transferable K U) (k : T.Transferable K V) :
    (S.append T).Transferable K (T.extended U V) := by
  intro I B G hg p t he
  obtain ⟨P,hP,hD⟩ := h G hg (T.old ∘ p) (T.vicinity t).some he
  obtain ⟨Q,hQ,hE⟩ := k P.H P.good (p ∘ P.σ) (t.comp P.inc.tendsto_atTop) (fun i => (P.hit i).symm)
  let J := P.proj.append Q.proj
  have self : (J.old : _ → _) = P.proj.old ∘ Q.proj.old := funext (P.proj.append_old Q.proj)
  have maps (u : Space E.f → ℝ) : (u ∘ T.old) ∘ Q.H.push = (u ∘ P.H.push) ∘ Q.proj.old :=
    funext fun q => congrArg u (Q.proj.square q)
  let M : (S.append T).Transport K (T.extended U V) G p :=
    { σ := P.σ ∘ Q.σ, inc := P.inc.comp Q.inc,J := Q.J,box := Q.box,H := Q.H,good := Q.good,
      proj := J, hit := Q.hit,
      previous := fun i => (congrFun self _).trans ((congrArg P.proj.old (Q.previous i)).trans (P.previous _)),
      pull := by
        intro f hf
        rw [self]
        exact Q.pull _ (P.pull f hf)
      widths := by
        rintro _ (⟨u,hu,rfl⟩|hu)
        · rw [maps]; exact Q.pull _ (P.widths _ hu)
        exact Q.widths _ hu }
  refine ⟨M,fun L R hl => ?_,fun d => hE (hD d)⟩
  have h₁ := hP L R (fun u hu => hl (u ∘ T.old) (.inl ⟨u,hu,rfl⟩))
  have h₂ := hQ (L.pull P.inc.tendsto_atTop) (P.output R)
    (fun u hu => (hl u (.inr hu)).pull P.inc.tendsto_atTop)
  have hp := (Program.append P.inc h₁ h₂).germ (Eventually.of_forall (congrFun self.symm))
  refine hp.restrict ?_
  rintro f (⟨u,hu,rfl⟩ | ⟨u,(⟨v,hv,rfl⟩|hu),rfl⟩)
  · exact .inl ⟨_,.inl ⟨_,hu,rfl⟩,congrArg (u ∘ ·) self.symm⟩
  · exact .inl ⟨_,.inr ⟨_,hv,rfl⟩,(maps v).symm⟩
  exact .inr ⟨u,hu,rfl⟩

end Slots

theorem SlotTower.transferable (s : SlotTower S U) (w : K.WidthRules) : S.Transferable K U := by
  induction s with
  | empty => exact Slots.transfer_empty _
  | one P => exact P.transferable w
  | append _ _ ih ik => exact ih.append ik

end Hilbert16.Insertion
