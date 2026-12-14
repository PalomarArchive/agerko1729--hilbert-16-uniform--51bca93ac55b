module

public import Hilbert16.Flags.FirstRoute
public import Hilbert16.Flags.TravelTrim

@[expose] public section

/-! When a change of bands tends to zero at each moving flank,
all the recovered centre rows have the same limit. -/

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


def Adjacent (k : ℕ) : {q : ℕ} → Tree n Y q → (q ≤ n+1) → Prop
  | 0,_,_ => True
  | q+1,D,h => Tendsto (D.root ∘ X (q+1) - (D.next 0).root ∘ X q)
      (T.flank (top h) k) (𝓝 0) ∧ Adjacent k (D.next 0) ((Nat.le_succ _).trans h)

def CenterLimits (k : ℕ) (c : ℂ) : {q : ℕ} → Tree n Y q → (q ≤ n+1) → Prop
  | 0,_,_ => True
  | q+1,D,h => (∀ᶠ δ in 𝓝[>] 0,Tendsto (D.root ∘ X (q+1)) (T.points k (T.active (top h) δ)) (𝓝 c)) ∧
    CenterLimits k c (D.next 0) ((Nat.le_succ _).trans h)

variable {T W X} {h : q ≤ n+1} {c : ℂ} {g : Y → ℂ}

lemma Adjacent.later (hh : T.Adjacent X k D h) (hk : k ≤ d) : T.Adjacent X d D h := by
  induction q with
  | zero => trivial
  | succ q ih => exact ⟨hh.1.mono_left (T.flank_later _ hk),ih hh.2⟩

lemma CenterLimits.later (hh : T.CenterLimits X k c D h) (hk : k ≤ d) : T.CenterLimits X d c D h := by
  induction q with
  | zero => trivial
  | succ q ih => exact ⟨hh.1.mono (fun _ ht => ht.mono_left (T.later hk)),ih hh.2⟩

variable [m.NeBot] [NormedAddCommGroup Y] [NormedSpace ℂ Y]

theorem Reads.center_side (hm : Reads X R w (.step V S H))
    (hl : Tree.Legal J (.step V S H)) (hf : T.Travel W X (.step V S H) hq)
    (hk : K ⊆ J) (ho : T.Endpoints X K) (hg : T.Passable R (top hq) k w G)
    (h : T.Selections W R) (hw : T.Weights W) (hp : T.Similar W)
    (hv : Tree.First J (.step V S H) 0 g d)
    (ht : Tendsto (fun x => g (X 0 x).2) (T.points 0 (T.zone 0)) (𝓝 c)) :
    Tendsto ((H 0).root ∘ X q) (T.flank (top hq) (k+d)) (𝓝 c) := by
  by_cases hi : top hq = 0
  · have heq : q = 0 := congrArg Fin.val hi
    subst q
    have he := hv.at_order
    rw [Exponent.toList_succ,Tree.array_next] at he
    change (H 0).array [] = g at he
    obtain ⟨d',hh⟩ := hv.cleared.next.first
    change Tree.First J (H 0) 0 ((H 0).array []) d' at hh
    rw [he] at hh
    have hx := (T.flank_le 0 (k+d)).trans (T.later (Nat.zero_le _))
    refine (ht.mono_left hx).congr' ?_
    exact (ho.mem.filter_mono hx).mono fun x hx => (hh.terminal.1 (X 0 x) (hk hx)).symm
  have he := hm.first_route (μ:=0) hl hf hk ho hp ht hv (fun _ => rfl)
  have hu := he.flank_child hg h hw hi
  simpa only [products_null,Pi.zero_apply,one_mul,hm.child] using hu

theorem Reads.center_zone {D : Tree n Y (q+1)} (hm : Reads X R w D) (hl : D.Legal J) (hf : T.Travel W X D hq)
    (hk : K ⊆ J) (ho : T.Endpoints X K) (hg : T.Passable R (top hq) k w G)
    (he : T.Selections W R) (hw : T.Weights W) (hp : T.Similar W)
    (hv : Tree.First J D 0 g d) (ht : Tendsto (fun x => g (X 0 x).2) (T.points 0 (T.zone 0)) (𝓝 c))
    (hs : T.Adjacent X k D hq) (hu : G =ᶠ[T.flank (top hq) k] D.root ∘ X (q+1)) :
    Tendsto G (T.points (k+d) (T.zone (top hq))) (𝓝 c) := by
  have hh := hm.first_route (μ:=0) hl hf hk ho hp ht hv (fun _ => rfl)
  have hside : Tendsto G (T.flank (top hq) (k+d)) (𝓝 c) := by
    cases D with
    | step V S H =>
      have ha := T.flank_later (top hq) (Nat.le_add_right k d)
      have h₁ := hm.center_side hl hf hk ho hg he hw hp hv ht
      have h₂ := (hs.1.mono_left ha).add h₁
      rw [zero_add] at h₂
      refine h₂.congr' ?_
      filter_upwards [hu.filter_mono ha] with x hx
      exact (sub_add_cancel _ _).trans hx.symm
  refine tendsto_def.mpr fun s hs => T.flank_join (hside.eventually hs) fun δ hd => ?_
  have hu := hh.fixed_margin he hw hg hd
  rw [products_null,one_mul] at hu
  exact hu.eventually hs

end Hilbert16.Flags.Layout.Moving
