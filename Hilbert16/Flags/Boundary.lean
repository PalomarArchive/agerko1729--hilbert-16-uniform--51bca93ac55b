module

public import Hilbert16.Flags.NearArithmetic

@[expose] public section

/-! One stage and one buffer threshold suffice for the
zero-order side limits along a finite zero branch. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type*} {β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p drift}
  {ord : β × ℂ → Y} {k d : ℕ} {D : Tree n Y q} {h : q ≤ n+1}
namespace Moving

def Boundary (T : L.Moving m A B U p drift) (ord : β × ℂ → Y) : {q : ℕ} → Tree n Y q → (q ≤ n+1) → Prop
  | 0,_,_ => True
  | _+1,D,h => T.SideLimit ord D h ∧ Boundary T ord (D.next 0) ((Nat.le_succ _).trans h)

lemma SideLimit.delay {D : Tree n Y (q+1)} {h : q+1 ≤ n+1} (hh : T.SideLimit ord D h) (k : ℕ) :
    (T.delay k).SideLimit ord D h := by
  rw [SideLimit,T.delay_flank,add_zero]
  exact hh.mono_left (T.flank_later _ (Nat.zero_le k))

lemma Boundary.delay (hh : T.Boundary ord D h) (k : ℕ) : (T.delay k).Boundary ord D h := by
  induction q with
  | zero => trivial
  | succ q ih => exact ⟨hh.1.delay k,ih hh.2⟩

lemma Boundary.later (hh : (T.delay k).Boundary ord D h) (hd : k ≤ d) : (T.delay d).Boundary ord D h := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [← T.delay_delay]
  exact hh.delay _

end Moving
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {bg : Fin (n+1) → Y → ℂ} {J K : Set Y}

theorem SideTree.boundary (hs : L.SideTree bg J D h) (hc : IsCompact J) :
    ∃ k, ∀ᶠ A in atTop, ∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ} (T : L.Moving m A B U p)
      {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord → (T.delay k).Boundary ord D h := by
  induction q with
  | zero => exact ⟨0,.of_forall fun _ _ _ _ _ _ _ _ _ _ _ => trivial⟩
  | succ q ih =>
    obtain ⟨k,hk⟩ := SideFit.limits (hq := h) (hs.1 J Subset.rfl hc)
    obtain ⟨d,hd⟩ := ih (hs.2 0)
    refine ⟨k+d,?_⟩
    filter_upwards [hk,hd] with A hk hd β m _ B U p T ord K hi
    refine ⟨?_,(hd T hi).later (Nat.le_add_left _ _)⟩
    rw [← T.delay_delay]
    exact (hk T hi).delay _

end Hilbert16.Flags.Layout
