module

public import Hilbert16.Flags.Spans.Trace
public import Hilbert16.Flags.CenterTrace

@[expose] public section

/-! The terminal pilot and transversal side estimates control all vertical jets. -/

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

def Spans (k : ℕ) (D : Tree n Y (n+1)) (c : ℂ) : Prop :=
  ∀ i,∀ᶠ δ in 𝓝[>] (0:ℝ),∀ N : ℕ,∀ ε > 0,∀ᶠ x in T.points k (T.active i δ),
    TinySpan (sectionAt x.1 (D.root ∘ X (n+1) - fun _ => c))
      (D.centerRow i (X (i.val+1) x)-c) N ε x.2

variable {T W X} {c : ℂ}

lemma Pilot.delay (h : T.Pilot G c) (d : ℕ) : (T.delay d).Pilot G c := by
  obtain ⟨r,hr,hd⟩ := h
  refine ⟨r,hr,fun e he => ?_⟩
  exact (hd e he).filter_mono (T.delay_le _ _ _)

lemma CloseSides.delay (h : T.CloseSides X k D b) : (T.delay k).CloseSides X 0 D b := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨?_,ih h.2⟩
    rw [T.delay_flank,add_zero]
    exact h.1

variable {D : Tree n Y (n+1)}
lemma Spans.later (h : T.Spans X k D c) (hk : k ≤ d) : T.Spans X d D c := by
  intro i
  filter_upwards [h i] with δ h N ε he
  exact (h N ε he).filter_mono (T.later hk)

lemma Spans.shift (h : (T.delay k).Spans X d D c) : T.Spans X (k+d) D c := by
  intro i
  filter_upwards [h i] with δ h N ε he
  specialize h N ε he
  rwa [T.delay_points] at h

variable [m.NeBot] [NormedAddCommGroup Y] [NormedSpace ℂ Y]

lemma Traversal.spans_of_closeSides (h : T.Traversal W X J D)
    (hc : D.Cleared J 0) (hs : T.CloseSides X 0 D le_rfl)
    (hz : T.Pilot (fun x => D.centerValue (X 0 x).2) c)
    (ha : ∀ᶠ x in T.points 0 (T.zone 0),AnalyticAt ℂ (sectionAt x.1 (D.root ∘ X (n+1))) (x.2.re:ℂ)) :
    T.Spans X (D.trimCost+1) D c := by
  obtain ⟨K,hK,ho⟩ := h.ends
  have hh := reads_journey X J D
  let R := journey X J D
  have hb : T.Passable R (Fin.last n) 0 [] (D.root ∘ X (n+1)) :=
    ⟨by simp,.of_forall fun _ => trivial,h.travel.1.whole,.of_forall fun _ _ _ _ => congrFun hh.root.symm _⟩
  obtain ⟨d,hd,hline⟩ := hh.zeroLine h.legal h.travel hc hs hK ho h.similar
  have ht := hb.regular.costs.thin_defect
  rw [T.annulus_last] at ht
  have hf : T.Shadows 0 (Fin.last n) (D.root ∘ X (n+1)) (raw R []) := by
    rw [hh.root]
    exact .of_forall fun _ => .rfl
  refine Spans.later (k:=d+1) ?_ (by omega)
  intro i
  have hu := hline.trace h.weights h.selections hz hb ht hf (Fin.le_last i)
  rw [zero_add,hh.rows,List.length_replicate] at hu
  have he : n+1-(n-i.val) = i.val+1 := by have := i.isLt;omega
  change T.TraceTo (d+1) i _ (D.centerRow i ∘ X (n+1-(n-i.val)) - fun _ => c) at hu
  rw [he] at hu
  filter_upwards [hu] with δ hu N ε he
  have hv := (T.active_zone i δ (d+1)).trans ((T.zone_le (Fin.zero_le i) _).trans (T.later (Nat.zero_le _)))
  filter_upwards [hu N ε he,ha.filter_mono hv] with x hu ha
  exact hu (ha.sub analyticAt_const)

theorem Traversal.spans (h : T.Traversal W X J D) (hc : D.Cleared J 0)
    (hp : T.SidePhase W) (he : T.EdgeDecay W X 0 D le_rfl)
    (hz : T.Pilot (fun x => D.centerValue (X 0 x).2) c)
    (ha : ∀ᶠ x in T.points 0 (T.zone 0),AnalyticAt ℂ (sectionAt x.1 (D.root ∘ X (n+1))) (x.2.re:ℂ)) :
    T.Spans X (2*D.trimCost+1) D c := by
  have hs := (h.exclude hp hc).closeSides hp (he.later (Nat.zero_le _)) h.legal
  have hu := (h.delay D.trimCost).spans_of_closeSides hc hs.delay (hz.delay D.trimCost)
    (ha.filter_mono (T.delay_le _ _ _))
  rw [two_mul,add_assoc]
  exact hu.shift

end Hilbert16.Flags.Layout.Moving
