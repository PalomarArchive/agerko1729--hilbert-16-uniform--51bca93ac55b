module

public import Hilbert16.Flags.ActiveNull

@[expose] public section

/-! On active bands, a signed expression with cleared prefix
recovers its ordinary center, simultaneously along the zero
branch with a common startup delay. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Transfer.Tree
open Flags
variable {Y : Type} {n q : ℕ}

lemma erase_zero_root (D : Tree n Y q) (h : q ≤ n+1) :
    (D.eraseAt h 0).root = D.root - D.centerValue ∘ Prod.snd := by
  rw [eraseAt,plus_root,atom_root,center_array]
  funext x
  simp [atomFn,sub_eq_add_neg]

lemma plus_next (D E : Tree n Y (q+1)) (t : ℝ) : (D.plus E).next t = (D.next t).plus (E.next t) := by
  change sum Finset.univ (fun i : Bool => (if i then D else E).next t) = _
  unfold plus
  congr 1
  funext i
  cases i <;> rfl

lemma erase_zero_next (D : Tree n Y (q+1)) (h : q+1 ≤ n+1) :
    (D.eraseAt h 0).next 0 = (D.next 0).eraseAt ((Nat.le_succ _).trans h) 0 := by
  rw [eraseAt,plus_next,atom_next,ite_eq_left (show 0 = Exponent.head (0 : Exponent (q+1)) from rfl),← center_array,eraseAt,← center_array]
  rfl

end Hilbert16.Transfer.Tree

namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type*} {β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {ord : β × ℂ → Y} {k d : ℕ} {D : Tree n Y q} {h : q ≤ n+1}

namespace Moving
def ActiveLimit (ord : β × ℂ → Y) (k : ℕ) : {q : ℕ} → Tree n Y q → (q ≤ n+1) → Prop
  | 0,_,_ => True
  | _+1,D,h => (∀ᶠ δ in 𝓝[>] (0:ℝ), Tendsto (T.eval ord D.root - D.centerValue ∘ ord)
      (T.points k (T.active (top h) δ)) (𝓝 0)) ∧ ActiveLimit ord k (D.next 0) ((Nat.le_succ _).trans h)

variable {T}
lemma ActiveNull.center (hn : T.ActiveNull ord k (D.eraseAt h 0) h) : T.ActiveLimit ord k D h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    obtain ⟨h₁,h₂⟩ := hn
    rw [Tree.erase_zero_root] at h₁
    rw [Tree.erase_zero_next] at h₂
    exact ⟨h₁,ih h₂⟩

lemma ActiveLimit.later (hl : T.ActiveLimit ord k D h) (hk : k ≤ d) : T.ActiveLimit ord d D h := by
  induction q with
  | zero => trivial
  | succ q ih => exact ⟨hl.1.mono (fun _ ht => ht.mono_left (T.later hk)),ih hl.2⟩

lemma activeLimit_delay : (T.delay d).ActiveLimit ord k D h ↔ T.ActiveLimit ord (d+k) D h := by
  induction q with
  | zero => rfl
  | succ q ih =>
    simp only [ActiveLimit,ih,T.delay_points]
    rfl

lemma ActiveLimit.trim (hl : T.ActiveLimit ord k D h) : T.ActiveLimit ord k D.trim h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    rw [ActiveLimit,Tree.trim_root,Tree.trim_centerValue,Tree.trim_center]
    exact ⟨hl.1,ih hl.2⟩

lemma ActiveLimit.whole {D : Tree n Y (n+1)} (h : T.ActiveLimit ord k D le_rfl) :
    Tendsto (T.eval ord D.root - D.centerValue ∘ ord) (T.points k (T.zone (Fin.last n))) (𝓝 0) := by
  obtain ⟨δ,hδ⟩ := h.1.exists
  rw [← T.active_last δ]
  exact hδ

end Moving

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {bg : Fin (n+1) → Y → ℂ} {J : Set Y}

def LimitAll (L : Layout f l n) (k : ℕ) (A : ℝ) (bg : Fin (n+1) → Y → ℂ) (J : Set Y)
    (D : Tree n Y q) (h : q ≤ n+1) : Prop :=
  ∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ} (T : L.Moving m A B U p)
    {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord → T.ActiveLimit ord k D h

theorem NearTree.recovery {D : Tree n Y (n+1)} (hd : L.NearTree bg J D le_rfl)
    (hs : L.SideTree bg J D le_rfl) (hv : D.Cleared J 0) (hc : IsCompact J) :
    ∃ k, ∀ᶠ A in atTop, L.LimitAll k A bg J D le_rfl := by
  let E := D.eraseAt le_rfl 0
  have hE := hd.eraseAt 0
  obtain ⟨a,ha⟩ := hE.fits
  obtain ⟨b,hb⟩ := (hs.eraseAt hd.legal 0).boundary hc
  let d := max a b
  refine ⟨d+2*E.trimCost,?_⟩
  filter_upwards [ha,hb] with A ha hb β m _ B U p T ord K hi
  let U := T.delay d
  let R := U.bands ord J E
  have hf := ha.later (le_max_left a b) T hi
  have hm := U.match_bands E J ord
  have hg : U.Passable R (Fin.last n) 0 [] (U.eval ord E.root) := by
    refine ⟨by simp,Eventually.of_forall fun _ => trivial,hf.1.whole,?_⟩
    rw [hm.root]
    exact Eventually.of_forall fun _ _ _ _ => rfl
  have hz : E.centerValue = 0 := by rw [Tree.center_array]; exact Tree.eraseAt_coeff _
  have hu := hm.active_null hE.legal hf (hv.erase le_rfl) hz ((hb T hi).later (le_max_right a b))
    hi.subset (hi.delay d).band hg (ha.expands hE.legal (hi.delay d)) (Eventually.of_forall fun _ => .rfl)
  rw [zero_add] at hu
  exact Moving.activeLimit_delay.mp hu.center

end Hilbert16.Flags.Layout
