module

public import Hilbert16.Flags.SeamInduction
public import Hilbert16.Flags.ProfileSection

@[expose] public section

/-! Equations on a horizontal path use the independent scale
slots and the restored ordinary coordinates. -/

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

def onState (L : Layout f l n) (bg : Fin (n+1)→Y→ℂ) (g : α→E→Y) (a : α) (w : E) :=
  L.jointPoint bg a (w.1,g a w)
def field (L : Layout f l n) (bg : Fin (n+1)→Y→ℂ) (g : α→E→Y) (D : Tree n Y (n+1)) (a : α) :=
  D.root ∘ onState L bg g a

def Solved (L : Layout f l n) (bg : Fin (n+1)→Y→ℂ) (P : Profile n ι)
    (a : α) (x : E) (b : Y) :=
  b-x.2 ∈ P.offsets ∧ P.solves (n+1) (L.jointPoint bg a (x.1,b))

omit [Fintype ι] in
lemma solved_iff (x : E) (b : Y) :
    Solved L bg P a x b ↔ P.Root L bg (n+1) (L.jointPoint bg a x) b := by
  obtain ⟨z,t⟩ := x
  rw [Profile.Root,Profile.point,L.joint_rebuild]
  rfl

omit [Fintype ι] in
@[simp] lemma displace_fst (p : E × ℂ) : (displace v p).1=p.1.1 := by
  change p.1.1+p.2*(0:ℂ)=p.1.1
  simp

omit [Fintype ι] in
@[simp] lemma displace_snd (p : E × ℂ) : (displace v p).2=p.1.2+p.2 • lift v := rfl

omit [Fintype ι] in
lemma Solved.step {t : ℂ} {b : ι→ℂ}
    (h : Solved L bg P a (displace v (w,t)) b)
    (hz : D.root (L.jointPoint bg a (w.1,b))=0) :
    Solved L bg (P.step (lift v) D) a w b := by
  simp only [Solved,displace_fst,displace_snd] at h
  exact ⟨⟨t,by rw [sub_sub];exact h.1⟩,h.2,by rwa [Tree.centralBranch_self]⟩

structure Chart (L : Layout f l n) (bg : Fin (n+1)→Y→ℂ) (P : Profile n ι)
    (g : α→E→Y) (a : α) (w : E) : Prop where
  analytic : AnalyticAt ℂ (g a) w
  graph : ∀ᶠ p : E × Y in 𝓝 (w,g a w),Solved L bg P a p.1 p.2 ↔ p.2=g a p.1

lemma Chart.here (h : Chart L bg P g a w) : Solved L bg P a w (g a w) := h.graph.self_of_nhds.mpr rfl

lemma Chart.near (h : Chart L bg P g a w) : ∀ᶠ p in 𝓝 w,Solved L bg P a p (g a p) :=
  (((continuousAt_id.prodMk h.analytic.continuousAt).tendsto).eventually h.graph).mono fun _ ht => ht.mpr rfl

def starts (_ : α) (p : E) := p.2

lemma Chart.empty : Chart L bg .empty starts a w := by
  refine ⟨analyticAt_snd,.of_forall fun p => ?_⟩
  simp only [Solved,Profile.offsets,mem_singleton_iff,Profile.solves,and_true,sub_eq_zero,starts]

end Hilbert16.Flags.RealProfile

