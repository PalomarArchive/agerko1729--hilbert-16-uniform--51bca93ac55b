module

public import Hilbert16.Flags.CenterSide

@[expose] public section

/-! All active centre rows have the same value at the limit. -/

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


variable {T W X} {c : ℂ} [m.NeBot] [NormedAddCommGroup Y] [NormedSpace ℂ Y]

theorem Reads.all_centers {D : Tree n Y (q+1)}
    (hm : Reads X R w D) (hl : D.Legal J) (hf : T.Travel W X D hq) (hc : D.Cleared J 0)
    (hz : Tendsto (fun x => D.centerValue (X 0 x).2) (T.points 0 (T.zone 0)) (𝓝 c))
    (hs : T.Adjacent X 0 D hq)
    (hk : K ⊆ J) (ho : T.Endpoints X K) (hg : T.Passable R (top hq) k w G) (he : T.Selections W R) (hw : T.Weights W) (hW : T.Similar W)
    (hu : T.ActiveSame (top hq) k G (D.root ∘ X (q+1))) :
    T.CenterLimits X (k+D.trimCost) c D hq := by
  induction q using Nat.strong_induction_on generalizing k G w with
  | h q ih =>
    obtain ⟨b,hb,hv⟩ := hc.first_cost
    have hr := hm.center_zone hl hf hk ho hg he hw hW hv hz (hs.later (Nat.zero_le k)) hu.flank
    have ha : k+b ≤ k+D.trimCost := Nat.add_le_add_left hb k
    refine ⟨?_,?_⟩
    · filter_upwards [hu] with δ hu
      exact (hr.mono_left ((T.active_zone _ δ _).trans (T.later ha))).congr' (hu.filter_mono (T.later (by omega)))
    cases q with
    | zero => trivial
    | succ q =>
      have hi : top hq ≠ 0 := by intro e; have h := congrArg Fin.val e; simp [top] at h
      cases D with
      | step V S H =>
        have ht := hm.cut hl hf hk ho hW (t := 0) (fun _ ht => hc.below ht)
        obtain ⟨ε,hε,hp⟩ := (tiny.and (hg.follow_weight hi ht he hw)).exists
        have hu := T.patch_active (G := Expansion.weight (W (top hq)) 0 * G)
          (F := Moving.child R w 0) hi hε (k+3*(Tree.budget S 0).card+1)
        conv at hu => rhs; rw [hm.child]
        have hh := ih q (Nat.lt_succ_self q) (hm.next 0) (hl.2 0) (hf.2.1 0) hc.next hz hs.2 hp hu
        refine hh.later ?_
        change k+3*(Tree.budget S 0).card+1+(H 0).trimCost ≤ k+(3*(Tree.budget S 0).card+3+(H 0).trimCost)
        omega

theorem Traversal.centers {D : Tree n Y (n+1)} (h : T.Traversal W X J D)
    (hc : D.Cleared J 0) (hs : T.Adjacent X 0 D le_rfl)
    (hz : Tendsto (fun x => D.centerValue (X 0 x).2) (T.points 0 (T.zone 0)) (𝓝 c)) :
    T.CenterLimits X D.trimCost c D le_rfl := by
  obtain ⟨K,hK,ho⟩ := h.ends
  have hh := reads_journey X J D
  have hb : T.Passable (journey X J D) (Fin.last n) 0 [] (D.root ∘ X (n+1)) :=
    ⟨by simp,.of_forall fun _ => trivial,h.travel.1.whole,.of_forall fun _ _ _ _ => congrFun hh.root.symm _⟩
  have hr := hh.all_centers h.legal h.travel hc hz hs hK ho hb h.selections h.weights h.similar (.of_forall fun _ => .rfl)
  rwa [Nat.zero_add] at hr

end Hilbert16.Flags.Layout.Moving
