module

public import Hilbert16.Flags.SeamAdvance

@[expose] public section

/-! Test a clean pivot and its repeated tangent derivatives
on the same register. Their terminal values give the vertical
slope and its higher Taylor coefficients. -/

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
    {a : β→α} {w : ℂ × (ι→ℂ)} {g : α → ℂ × (ι→ℂ)→ι→ℂ} {c : ℝ}

variable {y' : ι→ℝ} {φ : β→ℂ→ι→ℂ} {N : ℕ}
local notation "F" => field L bg g D
local notation "g₁" => inheritState v F g
local notation "P₁" => Profile.step P (lift v) D
open Layout.Deck Metric

variable {H : Point n (ι→ℂ)→ℂ}

variable {D' : Tree n (ι→ℂ) (n+1)} {b : (ι→ℂ)→ι→ℂ}
  {C : L.Register bg y'} {J : Set (ι→ℂ)}
local notation "T" => Profile.motion L bg P (lift v)
local notation "Λ" => moving l B
local notation "P₀" => Panels.Differentiates (Register.panel C) J (GraphTangent.sense L bg T) (GraphTangent.atTip T) (n+1)

def Survey (L : Layout f l n) (B : ℝ) (y : ι→ℝ) (bg : Fin (n+1)→Y→ℂ) (g : α→E→Y)
    (b : Y→Y) (C : L.Register bg y') (J : Set Y) :=
    ∀ (D : Tree n Y (n+1)),C.panel.Fits J D → D.Clean → ∀ (H : α→E→ℂ),
      Agreement (moving l B) y (field L bg g D) H →
      ∀ N,∃ d ≥ N,Traces L B y H (D.centerValue ∘ b) d

lemma successive (hp : P₀) (hD : C.panel.Fits J D) (hc : D.Clean) (j : ℕ) :
    ∃ D' : Tree n Y (n+1),C.panel.Fits J D' ∧ D'.Clean ∧ D'.root=repeated L bg P (lift v) D.root j ∧
      D'.centerValue=(GraphTangent.atTip T)^[j] D.centerValue := by
  induction j with
  | zero => exact ⟨D,hD,hc,rfl,rfl⟩
  | succ j ih =>
    obtain ⟨U,hU,hc,he,hv⟩ := ih
    obtain ⟨V,hV,hr,hi⟩ := hp U hU
    obtain ⟨hv',ht,-⟩ := hi hc
    refine ⟨V,hV,hv',?_,?_⟩
    · simp only [hr,he,repeated,iterate_succ_apply']
    rw [ht,hv,iterate_succ_apply']

variable (h : Section L B y bg P g y') (hr : Survey L B y bg g b C J)
    (hb : AnalyticAt ℂ b (lift y)) (hj : b (lift y)∈J) (hd : C.panel.Fits J D) (hc : D.Clean)
    (hh : Hol (moving l B) y L bg g D.root)
include h hr hb hj hd hc hh

lemma Survey.slots (hp : P₀) (j N : ℕ) : Measured L B y (slot v F j)
    (((GraphTangent.atTip T)^[j] D.centerValue) (b (lift y))) N := by
  obtain ⟨U,hU,hu,he,hv⟩ := successive hp hd hc j
  have ha : Agreement Λ y (field L bg g U) (slot v F j) := by
    change Agreement Λ y (reads L bg g U.root) (slot v F j)
    rw [he]
    exact h.sound.agree h.charts hh v j
  have ht : AnalyticAt ℂ (U.centerValue ∘ b) (lift y) := by
    rw [Tree.center_array]
    exact (hU.legal.analytic_array _ _ hj).comp hb
  have hk := Traces.measured (hr U hU hu _ ha)
    ((h.charts.analytic hh).mono fun _ ht => slot_analytic ht j) ht N
  rw [hv] at hk
  exact hk

lemma Survey.pivot (hp : P₀) (hf : RealField Λ y F) (hu : D.centerValue (b (lift y))=0)
    (hv : (T).partialTip D (b (lift y)) = (c:ℂ)) (hn : c≠0) : Advance L B y v bg g D c := by
  have ha := hr.slots h hb hj hd hc hh hp
  have h₀ : Measured L B y F (D.centerValue (b (lift y))) 0 := ha 0 0
  have h₁ : Measured L B y (fun a => partialSlot v (F a)) ((T).partialTip D (b (lift y))) 0 := ha 1 0
  exact ⟨hh,hu ▸ h₀,hv ▸ h₁,hn,fun k => ⟨hf,fun j _ => ⟨_,ha j (k-j)⟩⟩⟩

theorem Section.solve [l.NeBot] (hp : P₀) (hf : RealField Λ y F) (hu : D.centerValue (b (lift y))=0)
    (hv : (T).partialTip D (b (lift y)) = (c:ℂ)) (hn : c≠0) :
    Section L B y bg P₁ g₁ y' :=
  h.advance (hr.pivot h hb hj hd hc hh hp hf hu hv hn)

end Hilbert16.Flags.RealProfile


