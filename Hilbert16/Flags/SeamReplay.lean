module

public import Hilbert16.Flags.SeamExtend

@[expose] public section

/-! Every real input that already solves the equations
is fixed exactly by the choice of the real and complex roots. -/

noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "R" => ℝ × (ι → ℝ)
local notation "E" => ℂ × (ι → ℂ)
local notation "Z" => (α × ℝ) × (ι → ℝ)
local notation "Ω" => SProd.sprod e (𝓝 y)
variable {l : Filter α} {B : ℝ} {n : ℕ} {f : Frame α} {L : Layout f l n}
open Layout Transfer
variable {bg : Fin (n+1)→(ι→ℂ)→ℂ} {P : Profile n ι} {D : Tree n (ι→ℂ) (n+1)}
    {a : α} {w : ℂ × (ι→ℂ)} {g : α → ℂ × (ι→ℂ)→ι→ℂ} {c : ℝ}

lemma choose_here {K N : Type} [RCLike K] {H : N × K→K} {p : N→K} {x : N}
    (h : H (x,p x)=0) : chooseRoot H p x = p x := by
  have he : nearestZero (fun s => H (x,p x+s)) = 0 :=
    nearestZero_eq (r:=0) (by simp) (by simpa) (fun _ ht _ => norm_le_zero_iff.mp ht)
  rw [chooseRoot,he,add_zero]

lemma root_here {F : α→ℂ × (ι→ℂ)→ℂ} {x : ℝ × (ι→ℝ)}
    (hz : F a (enter x)=0) : root v F a (enter x)=0 := by
  let H := jointTrial v (F a)
  have he : H (enter x,0)=0 := by simpa [H,jointTrial,displace] using hz
  have hf : realRoot 0 (reField enter H) x = 0 :=
    choose_here (p:=fun _ => 0) (congrArg re he)
  let p := ofReal ∘ realRoot 0 (reField enter H) ∘ leave
  have hp : p (enter x)=0 := by rw [show p (enter x)=(realRoot 0 (reField enter H) x:ℂ) from rfl,hf,ofReal_zero]
  exact (choose_here (p:=p) (hp.symm ▸ he)).trans hp

def Retracts (L : Layout f l n) (bg : Fin (n+1)→Y→ℂ) (P : Profile n ι) (g : α→E→Y) :=
  ∀ a (x : R),P.solves (n+1) (L.jointPoint bg a (enter x)) → g a (enter x) = lift x.2

lemma Retracts.empty : Retracts L bg .empty starts := fun _ _ _ => rfl

theorem Retracts.step (h : Retracts L bg P g) :
    Retracts L bg (P.step (lift v) D) (inheritState v (field L bg g D) g) := by
  intro a x ⟨hx,he⟩
  rw [Tree.centralBranch_self] at he
  have hg := h a x hx
  have hp : field L bg g D a (enter x)=0 := by
    rw [field,comp_apply,onState,hg]
    exact he
  rw [inheritState,comp_apply,next,root_here hp,displace,zero_smul,add_zero,hg]

end Hilbert16.Flags.RealProfile

