module

public import Hilbert16.Flags.DeckRoute
public import Hilbert16.Flags.Intrinsic.DeckBroad
public import Hilbert16.Flags.Intrinsic.FolioCenters

@[expose] public section

/-! A moving traversal covering the prescribed side and back
range gives all central bounds at the independent inputs. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Deck
open Complexify Transfer
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {y : ι→ℝ}
  {A B C M p q U r ε δ η R : ℝ} {d k t a : ℕ} {i : Fin (n+1)}
  {T : L.Roaming m A R U q 0}
  {J : Set (ι→ℂ)} {c : ℂ} {base : β × ℂ → Point n (ι→ℂ)}
local notation "X" => D.route bg ε base

def ConvergingRow (D : L.Deck m ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ)
    (C A r : ℝ) (i : Fin (n+1)) (V : Tree n (ι→ℂ) (a+1)) (c : ℂ) :=
  (∀ᶠ δ in 𝓝[>] (0:ℝ),Tendsto (V.root ∘ D.raw bg i) (D.active bg C i A r δ) (𝓝 c)) ∧
  (i ≠ 0 → ∀ s : Filter (β × ℂ),(∀ δ>0,s ≤ D.overlap bg C i A r δ) →
    Tendsto ((V.next 0).root ∘ D.raw bg (prev i)) s (𝓝 c) ∧
    ∀ x ∈ V.support.set,x < 0 → ∀ e,Expansion.Estimate s (fun z => (coord i (D.raw bg i z)).re)
      (Tree.crossingTerm (D.raw bg (prev i)) (coord i ∘ D.raw bg i) V x) e)

def Coverage (D : L.Deck m ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ)
    (C A r : ℝ) (c : ℂ) : {a : ℕ} → Tree n (ι→ℂ) a → (a ≤ n+1) → Prop
  | 0,_,_ => True
  | _+1,V,h => D.ConvergingRow bg C A r (top h) V c ∧ Coverage D bg C A r c (V.next 0) ((Nat.le_succ _).trans h)

variable [l.NeBot] [m.NeBot] (h : D.At bg ε T) (H : D.Data bg y M A B p d k)
  (G : D.Bounds bg y A B p U ε d) (hC : C ≤ B) (hR : R ≤ B)
  (hr : 2 ≤ r) (hq : r < q) (hd : r ≤ (d:ℝ)) (hs : ∀ᶠ x in m,T.stage t x ≤ -C)
include h H G hC hR hr hq hd hs

lemma Bounds.convergingRow {V : Tree n (ι→ℂ) (a+1)} {ha : a+1 ≤ n+1}
    (hv : T.CenterLimits X t c V ha) (hn : T.Excluded (D.phase bg ε) X t V ha)
    (hc : V.Cleared J 0) (ht : ∀ᶠ x in T.points 0 (T.zone 0),(X 0 x).2 ∈ J)
    (hz : Tendsto (fun x => V.centerValue (X 0 x).2) (T.points 0 (T.zone 0)) (𝓝 c)) :
    D.ConvergingRow bg C A r (top ha) V c := by
  let i := top ha
  constructor
  · obtain ⟨η,hη,hu,he⟩ := ((TestPath.small_parameters one_pos).and (hv.1.and (G.read h hR H (i:=i)))).exists
    filter_upwards [TestPath.small_parameters (half_pos hη.1)] with δ hδ
    have hh := G.guarded (i:=i) h H hC hr hq hd hs hδ.1.le (hδ.2.trans_lt (half_lt_self hη.1)) hη
    exact (hu.mono_left hh).congr' ((he.filter_mono (hh.trans (T.later (Nat.zero_le _)))).fun_comp V.root)
  intro hi s hu
  have hl := G.flank_of_overlap h H hC hr hq hd hs hi hu
  have hl' := hl.trans (T.flank_later _ (Nat.zero_le _))
  obtain ⟨_,h₁,h₂⟩ := G.flank (i:=i) h hR H
  have he : i ≠ 0 := hi
  have h₂ := previous_eq base (h₂.filter_mono hl')
  rw [previous,ite_eq_right he] at h₂
  change X a =ᶠ[s] D.raw bg (prev i) at h₂
  have h₁ : D.phase bg ε i =ᶠ[s] coord i ∘ D.raw bg i := (h₁.filter_mono hl').fun_comp (coord i)
  refine ⟨((hv.flank_child hc ht hz).mono_left hl).congr' (h₂.fun_comp _),fun u hu he e => ?_⟩
  obtain ⟨K,hK⟩ := hn.1 u hu he e
  refine ⟨K,?_⟩
  filter_upwards [hK.filter_mono hl,h₁,h₂] with x hx h₁ h₂
  change D.phase bg ε (top ha) x = coord (top ha) (D.raw bg (top ha) x) at h₁
  simpa only [Tree.crossingTerm,Pi.mul_apply,Expansion.weight,comp_apply,h₁,h₂] using hx

theorem Bounds.coverage {V : Tree n (ι→ℂ) a} {ha : a ≤ n+1}
    (hv : T.CenterLimits X t c V ha) (hn : T.Excluded (D.phase bg ε) X t V ha)
    (hc : V.Cleared J 0) (ht : ∀ᶠ x in T.points 0 (T.zone 0),(X 0 x).2 ∈ J)
    (hz : Tendsto (fun x => V.centerValue (X 0 x).2) (T.points 0 (T.zone 0)) (𝓝 c)) :
    D.Coverage bg C A r c V ha := by
  induction a with
  | zero => trivial
  | succ a ih => exact ⟨G.convergingRow h H hC hR hr hq hd hs hv hn hc ht hz,ih hv.2 hn.2 hc.next hz⟩

omit hs in
theorem Bounds.coverage_of_traversal {V : Tree n (ι→ℂ) (n+1)}
    (hc : V.Cleared J 0) (hv : T.Traversal (D.phase bg ε) X J V)
    (hp : T.SidePhase (D.phase bg ε)) (he : T.EdgeError (D.phase bg ε) X 0 V le_rfl)
    (hz : Tendsto (fun x => V.centerValue (base x).2) (T.points 0 (T.zone 0)) (𝓝 c))
    (hs : ∀ᶠ x in m,T.stage (2*V.trimCost) x ≤ -C) : D.Coverage bg C A r c V le_rfl := by
  obtain ⟨K,hK,hx⟩ := hv.ends
  exact G.coverage h H hC hR hr hq hd hs (hv.active_centers hc hp he hz)
    ((hv.exclude hp hc).later (by omega)) hc (hx.mem.mono fun _ ht => hK ht) hz

end Hilbert16.Flags.Layout.Deck
