module

public import Hilbert16.Flags.TravelSettle
public import Hilbert16.Flags.TrialInterface
public import Hilbert16.Flags.PanelOperation

@[expose] public section

/-! From the collected transitions to genuine traversals,
assuming active-row control for the actual evaluation
of each field in the given algebra. -/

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

structure Visits (P : Panels n Y) (J : Set Y) : Prop where
  near : ∀ i F,F ∈ P.ring J (i.val+1) → T.NearRow i (F ∘ X (i.val+1))
  narrow : ∀ (i : Fin (n+1)) (D : Tree n Y (i.val+1)),P.Fits J D →
    Tree.Crossing (X (i.val+1)) (X i.val) (W i) (T.narrow i 0) D
  ends : ∃ K ⊆ J,T.Endpoints X K
  phase : T.Similar W

variable {T W X} {P : Panels n Y}

theorem Visits.travel (h : T.Visits W X P J) (hf : P.Fits J D) (b : q ≤ n+1) :
    T.Travel W X D b := by
  induction q with
  | zero => trivial
  | succ q ih =>
    exact ⟨h.near (top b) D.root hf.mem,fun t => ih (hf.next t) _,h.narrow (top b) D hf⟩

def TravelsIndividually (T : L.Moving m A B U p drift)
    (W : Fin (n+1) → β × ℂ → ℂ) (X : ℕ → β × ℂ → Point n Y) (P : Panels n Y) (J : Set Y) :=
  ∀ᶠ a in m,∃ d,((T.D a).moving.delay d).Visits (fun i t => W i (a,t.2))
    (fun q t => X q (a,t.2)) P J

theorem Visits.traversal (h : T.Visits W X P J) (hi : T.TravelsIndividually W X P J)
    (hw : T.Weights W) (hs : ∀ᶠ x in T.points 0 (T.zone 0),(X 0 x).1 0 = T.Z 0 x)
    {D : Tree n Y (n+1)} (hf : P.Fits J D) : T.Traversal W X J D := by
  refine ⟨hf.legal,h.travel hf le_rfl,h.ends,h.phase,hw,?_,hs⟩
  filter_upwards [hi] with a ha
  obtain ⟨d,ha⟩ := ha
  obtain ⟨K,hK,he⟩ := ha.ends
  exact (T.D a).selections_delayed d _ (fun q z => X q (a,z)) hf.legal (ha.travel hf le_rfl) hK he ha.phase


end Hilbert16.Flags.Layout.Moving
