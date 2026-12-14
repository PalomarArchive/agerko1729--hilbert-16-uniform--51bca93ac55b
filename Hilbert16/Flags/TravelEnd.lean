module

public import Hilbert16.Flags.TreeTravel

@[expose] public section

/-! Estimates for an incoming row or a terminal value are taken
at that row's own inputs. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Gluing Transfer
variable {α : Type*} {β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k d : ℕ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
  {q : ℕ} {Y : Type} {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
  (W : Fin (n+1) → β × ℂ → ℂ) (X : ℕ → β × ℂ → Point n Y)
  {V : Point n Y → ℂ} {S : Support} {H : ℝ → Tree n Y q} {D : Tree n Y q} {hq : q+1 ≤ n+1}


variable [NormedAddCommGroup Y] [NormedSpace ℂ Y]
structure Endpoints (K : Set Y) : Prop where
  compact : IsCompact K
  mem : ∀ᶠ x in T.points 0 (T.zone 0),(X 0 x).2 ∈ K

variable {T W X}

lemma Reads.locate {b : ℕ} {h : q ≤ n+1} (hm : Reads X R w D) (hl : D.Legal J) (hf : T.Travel W X D h)
    (u : List ℝ) (hu : u.length+b=q) :
    ∃ (d : Tree n Y b) (hh : b ≤ n+1), Reads X R (w++u) d ∧ d.Legal J ∧ T.Travel W X d hh := by
  induction u generalizing q w with
  | nil =>
    simp only [List.length_nil,zero_add] at hu
    subst b
    rw [List.append_nil]
    exact ⟨D,h,hm,hl,hf⟩
  | cons t u ih =>
    cases D with
    | pair F => simp at hu
    | step V S H =>
      obtain ⟨d,hh,hm,hl,hf⟩ := ih (hm.next t) (hl.2 t) (hf.2.1 t) (by simp only [List.length_cons] at hu; omega)
      rw [List.append_assoc] at hm
      exact ⟨d,hh,hm,hl,hf⟩

variable [m.NeBot]

lemma Reads.bounded {D : Tree n Y 0} (hm : Reads X R w D) (hl : D.Legal J) (hk : K ⊆ J)
    (ho : T.Endpoints X K) : ∀ᶠ ε in 𝓝[>] 0, ∃ C, ∀ᶠ x in T.points 0 (T.collar 0 ε),
      ‖raw R w x‖ ≤ Real.exp C := by
  cases D with
  | pair F =>
    have h (σ) : ContinuousOn (fun y => ‖F σ y‖) K := fun y hy => (hl σ y (hk hy)).continuousAt.norm.continuousWithinAt
    choose c hc using fun σ => (ho.compact.image_of_continuousOn (h σ)).bddAbove
    let C := max (c false) (c true)
    have hC (σ) (y : Y) (hy : y ∈ K) : ‖F σ y‖ ≤ C :=
      (hc σ (mem_image_of_mem _ hy)).trans (by cases σ <;> simp [C])
    rw [hm.root]
    filter_upwards [tiny] with ε he
    refine ⟨C,?_⟩
    filter_upwards [ho.mem.filter_mono (T.collar_zone 0 0 he)] with x hx
    exact (hC _ _ hx).trans (by linarith [Real.add_one_le_exp C])

omit [NormedSpace ℂ Y] in
lemma Reads.terminal_zero {D : Tree n Y 0} (hm : Reads X R w D) (hk : K ⊆ J) (ho : T.Endpoints X K)
    (hz : ∀ y ∈ J, ∀ σ,D.sideArray σ [] y = 0) : ∀ᶠ ε in 𝓝[>] 0,
      (fun _ => (0:ℂ)) =ᶠ[T.points 0 (T.collar 0 ε)] raw R w := by
  cases D
  rw [hm.root]
  filter_upwards [tiny] with ε he
  filter_upwards [ho.mem.filter_mono (T.collar_zone 0 0 he)] with x hx
  exact (hz _ (hk hx) _).symm



end Hilbert16.Flags.Layout.Moving
