module

public import Hilbert16.Flags.RouteFlank
public import Hilbert16.Flags.NearTree

@[expose] public section

/-! Read a coefficient tree at receding ordinary inputs and
scale coordinates. The input may change between adjacent bands. -/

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



def Similar := ∀ i,(T.collars i 0).Comparable (W i)

def Travel : {q : ℕ} → Tree n Y q → (q ≤ n+1) → Prop
  | 0,_,_ => True
  | q+1,D,h => T.NearRow (top h) (D.root ∘ X (q+1)) ∧
    (∀ t, Travel (D.next t) ((Nat.le_succ _).trans h)) ∧
    ∀ d,Expansion.Estimate (T.narrow (top h) 0) (fun x => (W (top h) x).re)
      (Collars.errorAt (W (top h)) (D.root ∘ X (q+1)) (fun t => (D.next t).root ∘ X q) (D.support.cut d)) d

def journey (J : Set Y) (D : Tree n Y q) (x : β) : TestPath.Bands (J → ℂ) where
  band w z := D.rows w (X (q-w.length) (x,z))
  array w y := D.marked w y

structure Reads (R : β → TestPath.Bands (J → ℂ)) (w : List ℝ) (D : Tree n Y q) : Prop where
  valid : ∀ x u, (R x).admissible (w++u)
  rows : ∀ u, raw R (w++u) = D.rows u ∘ X (q-u.length)
  array : ∀ x u y, (R x).array (w++u) y = D.marked u y

theorem reads_journey (J : Set Y) (D : Tree n Y q) : Reads X (journey X J D) [] D :=
  ⟨fun _ _ => trivial,fun _ => rfl,fun _ _ _ => rfl⟩

variable {T W X}

theorem Reads.root (h : Reads X R w D) : raw R w = D.root ∘ X q := by
  simpa only [List.append_nil,List.length_nil,Nat.sub_zero,Tree.rows] using h.rows []

theorem Reads.next (h : Reads X R w (.step V S H)) (t : ℝ) : Reads X R (w++[t]) (H t) := by
  refine ⟨fun x u => ?_, fun u => ?_,fun x u y => ?_⟩
  · rw [List.append_assoc]; exact h.valid x (t::u)
  · rw [List.append_assoc]
    have he := h.rows (t::u)
    rw [List.length_cons,Nat.succ_sub_succ_eq_sub] at he
    exact he
  rw [List.append_assoc]; exact h.array x (t::u) y

theorem Reads.child (h : Reads X R w (.step V S H)) (t) :
    Moving.child R w t = (H t).root ∘ X q := (h.next t).root

theorem Reads.zero (h : Reads X R w D) (hz : D.Null J) : ZeroAt (m:=m) R w :=
  .of_forall fun x u => funext fun y => (h.array x u y).trans (Tree.marked_eq_zero.mpr (hz _ _ y.2))

theorem Similar.later (h : T.Similar W) (i k) : (T.collars i k).Comparable (W i) :=
  fun b => (h i b).mono fun _ ⟨C,hC⟩ => ⟨C,hC.filter_mono (T.later (Nat.zero_le k))⟩

theorem Travel.incoming [m.NeBot] (hd : T.Travel W X D ((Nat.le_succ q).trans hq))
    (hi : top hq ≠ 0) : T.Patchable (top hq) (D.root ∘ X q) := by
  cases q with
  | zero => exact (hi rfl).elim
  | succ q => exact NearRow.patchable hd.1 hi

theorem Travel.delay {b : q ≤ n+1} (h : T.Travel W X D b) (d : ℕ) :
    (T.delay d).Travel W X D b := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨h.1.delay d,fun t => ih (h.2.1 t),fun r => ?_⟩
    rw [T.narrow_delay]
    obtain ⟨C,hC⟩ := h.2.2 r
    exact ⟨C,hC.filter_mono (T.narrow_later _ (Nat.zero_le _))⟩


end Hilbert16.Flags.Layout.Moving
