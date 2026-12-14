module

public import Hilbert16.Flags.SeamBound
public import Hilbert16.Flags.SeamTrial

@[expose] public section

/-! Finite Gaussian estimates for the successive directional
derivatives yield moving and fixed horizontal jet estimates. -/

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
variable {a : β → α} {u : β→ℝ} {φ : β→ℂ→ι→ℂ} {N : ℕ} {F G : α → ℂ × (ι→ℂ) → ℂ}
local notation "z₀" => (ofReal ∘ u)
variable {l : Filter α} {B : ℝ}
local notation "𝒞" => (α × ℝ) × (ℂ → (ι→ℂ))

variable {P : (ι→ℂ) → ℂ} {τ : α × ℝ → ℝ}
local notation "𝒫" => probes e y N
local notation "𝓤" => readArc F a φ

variable {n : ℕ} {f : Frame α} {L : Layout f l n}

variable {d : ℕ}
open DiscEstimate
variable {b c : ℝ} [l.NeBot]
structure Measured (L : Layout f l n) (B : ℝ) (y : ι→ℝ) (F : α→E→ℂ) (c : ℂ) (N : ℕ) : Prop where
  analytic : ∀ᶠ x in moving l B ×ˢ 𝓝 y,AnalyticAt ℂ (F x.1.1) (enter (parameter x))
  estimate : ∃ P : Y → ℂ,AnalyticAt ℂ P (lift y) ∧ P (lift y)=c ∧ ∃ d ≥ N,Bounds L B y F P N d

lemma Measured.both {c : ℂ} (h : Measured L B y F c N) : Observes (moving l B) y F c N ∧
    ∀ᶠ a in l,Observes (fixed a) y F c N := by
  obtain ⟨P,hP,rfl,d,hd,hb⟩ := h.estimate
  exact (hb.comparison hd h.analytic hP).both hP h.analytic

structure Readable (L : Layout f l n) (B : ℝ) (y v : ι→ℝ) (F : α→E→ℂ) (N : ℕ) : Prop where
  regular : RealField (moving l B) y F
  jet : ∀ j ≤ N,∃ c,Measured L B y (slot v F j) c (N-j)

lemma Readable.both (h : Readable L B y v F N) :
    Senses (moving l B) y v F N ∧ ∀ᶠ a in l,Senses (fixed a) y v F N := by
  constructor
  · refine ⟨h.regular,fun j hj => ?_⟩
    obtain ⟨c,h⟩ := h.jet j hj
    exact ⟨c,h.both.1⟩
  have ht : ∀ᶠ a in l,∀ j ≤ N,∃ c,Observes (fixed a) y (slot v F j) c (N-j) := by
    simp_rw [←Finset.mem_Iic]
    refine (eventually_all_finset _).mpr fun j hj => ?_
    obtain ⟨c,h⟩ := h.jet j (Finset.mem_Iic.mp hj)
    exact h.both.2.mono fun _ ht => ⟨c,ht⟩
  exact ((fixed_prod h.regular).and ht).mono fun _ hh => ⟨hh.1,hh.2⟩

theorem Readable.of_slot {C : ℕ → ℂ} (hr : RealField (moving l B) y F)
    (hj : ∀ j ≤ N,∃ P : Y → ℂ,AnalyticAt ℂ P (lift y) ∧ P (lift y)=C j ∧
      ∃ d ≥ N-j,Bounds L B y (slot v F j) P (N-j) d) : Readable L B y v F N :=
  ⟨hr,fun j hk => ⟨C j,hr.mono (fun _ ht => slot_analytic ht.1 j),hj j hk⟩⟩

end Hilbert16.Flags.RealProfile

