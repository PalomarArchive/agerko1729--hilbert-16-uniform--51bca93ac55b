module

public import Hilbert16.Flags.Intrinsic.RegisterTrim
public import Hilbert16.Flags.CentralBranch

@[expose] public section

/-! It suffices to test the successive central rows and
their immediate incoming junctions. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Register
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
  (C : L.Register bg y) {U : Tree n (ι→ℂ) q} {c : ℂ} {S : Set ℂ}

structure Limits (U : Tree n (ι→ℂ) q) (c : ℂ) : Prop where
  active : ∀ (i : Fin (n+1)),i.val+1 ≤ q → ∀ s ∈ C.active i,s.Reaches (U.centralBranch (i.val+1)).root c
  edge : ∀ (i : Fin (n+1)),i.val+1 ≤ q → ∀ j ∈ C.edge i.val,
    Tendsto ((U.centralBranch i.val).root ∘ j.after) j.l (𝓝 c)
  exclude : ∀ (i : Fin (n+1)),i.val+1 ≤ q → ∀ j ∈ C.edge i.val,∀ t ∈ (U.centralBranch (i.val+1)).support.set,t < 0 →
    ∀ d,Expansion.Estimate j.l (fun z => (j.phase z).re) (Tree.crossingTerm j.after j.phase (U.centralBranch (i.val+1)) t) d

variable {C}

lemma Limits.next {U : Tree n (ι→ℂ) (q+1)} (h : C.Limits U c) : C.Limits (U.next 0) c := by
  constructor
  · intro i hi;rw [← Tree.centralBranch_step U hi];exact h.active i (by omega)
  · intro i hi;rw [← Tree.centralBranch_step U (show i.val ≤ q by omega)];exact h.edge i (by omega)
  intro i hi;rw [← Tree.centralBranch_step U hi];exact h.exclude i (by omega)

theorem Limits.excludes (h : C.Limits U c) (hq : q ≤ n+1) : C.Excludes U := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨?_,ih h.next (by omega)⟩
    have hu := h.exclude (top hq) le_rfl
    change ∀ j ∈ C.edge q,∀ t ∈ (U.centralBranch (q+1)).support.set,t < 0 →
      ∀ d,Expansion.Estimate j.l (fun z => (j.phase z).re) (Tree.crossingTerm j.after j.phase (U.centralBranch (q+1)) t) d at hu
    rwa [Tree.centralBranch_self] at hu

theorem Limits.inside (h : C.Limits U c) (hq : q ≤ n+1) (hs : S ∈ 𝓝 c) : C.Inside S U := by
  obtain ⟨K,hK,hc,hk⟩ := compact_refine hs
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨?_,?_,ih h.next (by omega)⟩
    · rintro i rfl s hs
      have hh := h.active i le_rfl s hs
      rw [Tree.centralBranch_self] at hh
      exact hh.mono fun _ ht => ⟨K,hk,hc,ht.eventually hK⟩
    intro j hj
    have ht := h.edge (top hq) le_rfl j hj
    change Tendsto ((U.centralBranch q).root ∘ j.after) j.l (𝓝 c) at ht
    rw [Tree.centralBranch_step _ le_rfl,Tree.centralBranch_self] at ht
    exact ⟨K,hk,hc,ht.eventually hK⟩

end Hilbert16.Flags.Layout.Register
