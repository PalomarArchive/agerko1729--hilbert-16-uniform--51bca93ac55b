module

public import Hilbert16.Flags.Boundary

@[expose] public section

/-! A missing zero coefficient with cleared prefix implies
vanishing on the active bands at every later zero child. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Transfer.Tree
open Flags
variable {Y : Type} {n q : ℕ} {J : Set Y} {D : Tree n Y q}

lemma Cleared.first_cost (hh : D.Cleared J 0) : ∃ d ≤ D.trimCost, First J D 0 D.centerValue d := by
  induction D with
  | pair g => exact ⟨0,le_rfl,.pair _ hh.agrees⟩
  | step V S H ih =>
    obtain ⟨d,hd,he⟩ := ih 0 hh.next
    refine ⟨3*(budget S 0).card+1+d,?_,?_⟩
    · change _ ≤ 3*(budget S 0).card+3+(H 0).trimCost; omega
    rw [← Exponent.cons_zero]
    exact .step (fun _ ht => hh.below ht) he

end Hilbert16.Transfer.Tree

namespace Hilbert16.Flags.Layout.Moving
open Transfer
variable {α : Type*} {β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift) {i : Fin (n+1)} {ε : ℝ}
  {ord : β × ℂ → Y} {k d : ℕ} {D : Tree n Y q} {h : q ≤ n+1} {G F : β × ℂ → ℂ}

def ActiveNull (ord : β × ℂ → Y) (k : ℕ) : {q : ℕ} → Tree n Y q → (q ≤ n+1) → Prop
  | 0,_,_ => True
  | _+1,D,h => (∀ᶠ δ in 𝓝[>] (0:ℝ), Tendsto (T.eval ord D.root) (T.points k (T.active (top h) δ)) (𝓝 0)) ∧
    ActiveNull ord k (D.next 0) ((Nat.le_succ _).trans h)

def ActiveSame (i : Fin (n+1)) (k : ℕ) (G F : β × ℂ → ℂ) :=
  ∀ᶠ δ in 𝓝[>] (0:ℝ), G =ᶠ[T.points k (T.active i δ)] F

lemma patch_active (hi : i ≠ 0) (he : ε ∈ Ioc (0:ℝ) 1) (k : ℕ) :
    T.ActiveSame (prev i) k (T.patch i ε G F) F := by
  filter_upwards [TestPath.small_parameters he.1] with δ hd
  filter_upwards [T.here _ _] with x hx
  have hu : x.2 ∉ T.core i ε x.1 := fun hh => hx.1.2 _ (prev_lt hi)
    ((T.D x.1).core_antitone he ⟨hd.1,hd.2.trans he.2⟩ hd.2 hh)
  exact T.patch_outer ((T.D x.1).blend_zero he hu).eq_of_nhds

variable {T}
lemma ActiveSame.flank (hh : T.ActiveSame i k G F) : G =ᶠ[T.flank i k] F := by
  obtain ⟨δ,hd,he⟩ := (tiny.and hh).exists
  exact he.filter_mono (T.flank_active i k hd)

lemma ActiveNull.later (hh : T.ActiveNull ord k D h) (hk : k ≤ d) : T.ActiveNull ord d D h := by
  induction q with
  | zero => trivial
  | succ q ih => exact ⟨hh.1.mono (fun _ ht => ht.mono_left (T.later hk)),ih hh.2⟩

variable [m.NeBot] [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)}
  {w : List ℝ} {hq : q+1 ≤ n+1}

theorem Match.active_null [Driven drift] {D : Tree n Y (q+1)}
    (hm : T.Match ord R w D) (hl : D.Legal J) (hf : T.NearFits ord D hq) (hc : D.Cleared J 0)
    (hz : D.centerValue = 0) (hs : T.Boundary ord D hq)
    (hk : K ⊆ J) (ho : T.OnBand ord K 0) (hg : T.Passable R (top hq) k w G) (he : T.Expands R)
    (hu : T.ActiveSame (top hq) k G (T.eval ord D.root)) :
    T.ActiveNull ord (k+2*D.trimCost) D hq := by
  induction q using Nat.strong_induction_on generalizing k G w with
  | h q ih =>
    obtain ⟨b,hb,hv⟩ := hc.first_cost
    rw [hz] at hv
    have hr := hm.near_whole hl hf hk ho hg he hv hs.1 hu.flank
    have ha : k+b+3*(Tree.budget D.support 0).card+3 ≤ k+2*D.trimCost := by
      have hh : 3*(Tree.budget D.support 0).card+3 ≤ D.trimCost := Nat.le_add_right _ _
      omega
    refine ⟨?_,?_⟩
    · filter_upwards [hu] with δ hu
      exact (hr.mono_left ((T.active_zone _ δ _).trans (T.later ha))).congr' (hu.filter_mono (T.later (by omega)))
    cases q with
    | zero => trivial
    | succ q =>
      have hi : top hq ≠ 0 := by intro e; have h := congrArg Fin.val e; simp [top] at h
      cases D with
      | step V S H =>
        have ht := hm.near_budget hl hf hk ho (t := 0) (fun _ ht => hc.below ht)
        obtain ⟨ε,hε,hp⟩ := (tiny.and (hg.advance_eventually hi ht he)).exists
        have hu := T.patch_active (G := Expansion.weight (T.Z (top hq)) 0 * G)
          (F := Moving.child R w 0) hi hε (k+3*(Tree.budget S 0).card+1)
        conv at hu => rhs; rw [hm.child]
        have hh := ih q (Nat.lt_succ_self q) (hm.next 0) (hl.2 0) (hf.2.1 0) hc.next hz hs.2 hp hu
        refine hh.later ?_
        change k+3*(Tree.budget S 0).card+1+2*(H 0).trimCost ≤ k+2*(3*(Tree.budget S 0).card+3+(H 0).trimCost)
        omega

end Hilbert16.Flags.Layout.Moving
