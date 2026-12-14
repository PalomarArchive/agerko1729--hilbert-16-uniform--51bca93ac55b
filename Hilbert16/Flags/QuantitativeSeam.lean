module

public import Hilbert16.Flags.Spans.Traversal
public import Hilbert16.Flags.QuantitativeDisc

@[expose] public section

/-! On the real seam the derivatives agree with those of the
terminal pilot up to an explicit inverse scale. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Gluing Transfer
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k d : ℕ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
  {q : ℕ} {Y : Type} {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
  (W : Fin (n+1) → β × ℂ → ℂ) (X : ℕ → β × ℂ → Point n Y)
  {V : Point n Y → ℂ} {S : Support} {H : ℝ → Tree n Y q} {D : Tree n Y q} {b : q ≤ n+1} {hq : q+1 ≤ n+1}

open DiscEstimate


def SeamBound (k : ℕ) (D : Tree n Y (n+1)) (N : ℕ) :=
  let G := D.root ∘ X (n+1) - (fun x => D.centerValue (X 0 x).2)
  ∀ᶠ x in m,∀ u : ℝ,T.stage k x ≤ u → AnalyticAt ℂ (sectionAt x G) (u:ℂ) →
    TinyJet (sectionAt x G) N (T.val 0 (x,u))⁻¹ (u:ℂ)

variable {T W X} {c : ℂ} {D : Tree n Y (n+1)}
variable [m.NeBot] [NormedAddCommGroup Y] [NormedSpace ℂ Y]

lemma Traversal.seam_of_closeSides (h : T.Traversal W X J D)
    (hc : D.Cleared J 0) (hs : T.CloseSides X 0 D le_rfl)
    (hz : T.Pilot (fun x => D.centerValue (X 0 x).2) c)
    (N : ℕ) : T.SeamBound X (D.trimCost+1) D N := by
  obtain ⟨K,hK,ho⟩ := h.ends
  have hh := reads_journey X J D
  let R := journey X J D
  have hb : T.Passable R (Fin.last n) 0 [] (D.root ∘ X (n+1)) :=
    ⟨by simp,.of_forall fun _ => trivial,h.travel.1.whole,.of_forall fun _ _ _ _ => congrFun hh.root.symm _⟩
  obtain ⟨d,hd,hline⟩ := hh.zeroLine h.legal h.travel hc hs hK ho h.similar
  have ht := hb.regular.costs.thin_defect
  rw [T.annulus_last] at ht
  obtain ⟨F,v,hv,hF⟩ := hline.extend h.weights h.selections hz hb ht
  filter_upwards [hF.precision hv N] with x hh u hu
  exact hh u ((T.stage_mono (by omega) _).trans hu)

theorem Traversal.seam (h : T.Traversal W X J D) (hc : D.Cleared J 0)
    (hp : T.SidePhase W) (he : T.EdgeDecay W X 0 D le_rfl)
    (hz : T.Pilot (fun x => D.centerValue (X 0 x).2) c) (N : ℕ) :
    T.SeamBound X (2*D.trimCost+1) D N := by
  have hs := (h.exclude hp hc).closeSides hp (he.later (Nat.zero_le _)) h.legal
  have hu := (h.delay D.trimCost).seam_of_closeSides hc hs.delay (hz.delay D.trimCost) N
  filter_upwards [hu] with x hx u ht
  apply hx
  rw [T.delay_stage,← add_assoc,← two_mul]
  exact ht

end Hilbert16.Flags.Layout.Moving

