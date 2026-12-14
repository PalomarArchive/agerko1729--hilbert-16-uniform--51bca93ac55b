module

public import Hilbert16.Flags.Constrain

@[expose] public section

/-! One derivative tree for the whole pivot supplies
the slopes, and their reciprocals, at all levels. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "X" => Point n (ι → ℂ)
local notation "Ω" => Point n (ι → ℂ) → ℂ

open scoped Classical
namespace GraphTangent
variable (L bg) (T V : GraphTangent n ι) (D : Tree n (ι→ℂ) (n+1))
    {C R : L.Register bg y} {J K : Set (ι→ℂ)} {q : ℕ}
structure Derivative (C : L.Register bg y) (J : Set (ι→ℂ)) where
  tree : Tree n (ι→ℂ) (n+1)
  fits : C.panel.Fits J tree
  clean : tree.Clean
  tip : tree.centerValue = T.partialTip D
  rows : ∀ q ≤ n+1,(tree.centralBranch q).root = T.partialRow L bg D q

variable {L bg T D}

theorem derivative (h : C.panel.Differentiates J (T.sense L bg) T.atTip (n+1))
    (hd : C.panel.Fits J D) (hc : D.Clean) : Nonempty (T.Derivative L bg D C J) := by
  obtain ⟨E,hE,he,ht⟩ := h D hd
  obtain ⟨hg,hv,hr⟩ := ht hc
  exact ⟨E,hE,hg,hv,fun _ hk => hr.branch he hk⟩

variable (H : T.Derivative L bg D C J)

include H in
theorem Derivative.slopes : T.Slopes L bg D C J := by
  constructor
  · rw [← H.tip,Tree.center_array]
    exact H.fits.legal.analytic_array _
  intro q hq
  rw [← H.rows q hq]
  exact (Tree.branch_fits H.fits hq).uncharged (H.clean.branch hq)

lemma inside_branch {s : ℕ} {S : Set ℂ} {E : Tree n (ι→ℂ) s}
    (ht : C.Inside S E) (hq : q ≤ s) : C.Inside S (E.centralBranch q) := by
  induction s with
  | zero =>
    have : q=0 := by omega
    subst q;rwa [Tree.centralBranch_self]
  | succ s ih =>
    by_cases he : q=s+1
    · subst q;rwa [Tree.centralBranch_self]
    rw [Tree.centralBranch_step E (by omega)]
    exact ih ht.2.2 (by omega)

theorem Derivative.unit (ht : ∀ x ∈ J,T.partialTip D x ≠ 0)
    (hh : C.Inside {z | z ≠ 0} H.tree) : T.UnitSlopes L bg D C J := by
  refine ⟨ht,fun q hq => ?_⟩
  rw [← H.rows q hq]
  have hu : MapsTo (H.tree.centralBranch q).centerValue J {z | z ≠ 0} := by
    rw [Tree.centralBranch_value _ hq,H.tip]
    exact ht
  obtain ⟨E,hE,hc,he,_⟩ := (inside_branch hh hq).apply (Tree.branch_fits H.fits hq)
    (H.clean.branch hq) hu (g:=Inv.inv) (fun _ h => analyticAt_id.inv h)
  exact ⟨E,hE,.of_clean hc,he⟩
end GraphTangent
end Hilbert16.Flags.Layout
