module

public import Hilbert16.Flags.Intrinsic.DeckCoverage
public import Hilbert16.Flags.CentralBranch
public import Hilbert16.Flags.DeckEdges

@[expose] public section

/-! Extract central values and incoming weighted negative
rows on each of the raw deck junctions. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Transfer.Tree
open Flags
variable {Y : Type} {n q k : ℕ} {J : Set Y} {U : Tree n Y q}

lemma Cleared.zero_branch (h : U.Cleared J 0) (hk : k ≤ q) : (U.centralBranch k).Cleared J 0 := by
  induction q with
  | zero =>
    have : k=0 := by omega
    subst k
    rwa [centralBranch_self]
  | succ q ih =>
    by_cases he : k=q+1
    · subst k;rwa [centralBranch_self]
    rw [centralBranch_step U (by omega)]
    exact ih h.next (by omega)

end Hilbert16.Transfer.Tree
namespace Hilbert16.Flags.Layout.Deck
open Complexify Transfer
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {y : ι→ℝ}
  {A B r : ℝ} {i : Fin (n+1)} {J : Set (ι→ℂ)} {c : ℂ} {base : β × ℂ → Point n (ι→ℂ)}

omit [Fintype ι] in
theorem Coverage.row {U : Tree n (ι→ℂ) q} {h : q ≤ n+1} (hh : D.Coverage bg B A r c U h)
    (hi : i.val+1 ≤ q) : D.ConvergingRow bg B A r i (U.centralBranch (i.val+1)) c := by
  induction q with
  | zero => omega
  | succ q ih =>
    by_cases he : i.val=q
    · have hi : i=top h := Fin.ext he
      subst i
      change D.ConvergingRow bg B A r (top h) (U.centralBranch (q+1)) c
      rw [Tree.centralBranch_self]
      exact hh.1
    rw [Tree.centralBranch_step U (by omega)]
    exact ih hh.2 (by omega)

variable {U : Tree n (ι→ℂ) (n+1)} {s : Filter (β × ℂ)} (h : D.Coverage bg B A r c U le_rfl)
  (hc : U.Cleared J 0) (hi : D.Inward bg y B A r i s)
  (hb : ∀ᶠ x in s,(base x).2 ∈ J)
  (hz : Tendsto (fun x => U.centerValue (base x).2) s (𝓝 c))
  (hr : Tendsto (Complex.re ∘ coord i ∘ D.raw bg i) s atTop)
local notation "j" => D.junction bg base i s hr

include h hc hb hz
theorem Coverage.adjacent (hu : ∀ η>0,s ≤ D.overlap bg B i A r η) :
    Tendsto ((U.centralBranch i.val).root ∘ (j).after) s (𝓝 c) ∧
      ∀ t ∈ (U.centralBranch (i.val+1)).support.set,t < 0 → ∀ e,
        Expansion.Estimate s (fun x => ((j).phase x).re)
          (Tree.crossingTerm (j).after (j).phase (U.centralBranch (i.val+1)) t) e := by
  let V := U.centralBranch (i.val+1)
  have hv : V.Cleared J 0 := hc.zero_branch i.isLt
  rw [← Tree.centralBranch_next _ i.isLt]
  change Tendsto ((V.next 0).root ∘ D.previous bg base i) s (𝓝 c) ∧
    ∀ t ∈ V.support.set,t < 0 → ∀ e,Expansion.Estimate s (fun x => (coord i (D.raw bg i x)).re)
      (Tree.crossingTerm (D.previous bg base i) (coord i ∘ D.raw bg i) V t) e
  by_cases h₀ : i=0
  · subst i
    rw [previous,ite_eq_left rfl]
    change Tree n (ι→ℂ) 1 at V
    have he : V.centerValue = U.centerValue := Tree.centralBranch_value _ (by omega)
    have ht : (V.next 0).Cleared J 0 := hv.next
    obtain ⟨d,_,hd⟩ := ht.first_cost
    rw [← he] at hz
    refine ⟨hz.congr' (hb.mono fun x hx => (hd.terminal.1 (base x) hx).symm),fun t _ ht e => ?_⟩
    have hn : (V.next t).Null J := hv.below ht
    refine ⟨0,?_⟩
    filter_upwards [hb] with x hx
    have hu : (V.next t).root (base x) = 0 := by
      cases he : V.next t with
      | pair F => rw [he] at hn;exact hn [] _ hx (Tree.sign _)
    simp [Tree.crossingTerm,hu,Real.exp_nonneg]
  rw [previous,ite_eq_right h₀]
  exact (h.row i.isLt).2 h₀ s hu

include hi in
theorem Coverage.inward :
    Tendsto ((U.centralBranch i.val).root ∘ (j).after) s (𝓝 c) ∧
      ∀ t ∈ (U.centralBranch (i.val+1)).support.set,t < 0 → ∀ e,
        Expansion.Estimate s (fun x => ((j).phase x).re)
          (Tree.crossingTerm (j).after (j).phase (U.centralBranch (i.val+1)) t) e :=
  h.adjacent hc hb hz hr hi.1

end Hilbert16.Flags.Layout.Deck
