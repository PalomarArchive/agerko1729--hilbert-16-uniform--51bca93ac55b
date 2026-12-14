module

public import Hilbert16.Flags.Variations.Observed

@[expose] public section

/-! At a registered junction the upper central row inherits the
limit of its child. Use the first gap of the support to avoid
estimating positive terms individually. -/

noncomputable section
open Filter Function Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response TrialSegment Spectrum Implicit
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {side : Bool} {y : ι→ℝ}
local notation "Y" => (ι→ℂ)
local notation "X" => Point n (ι→ℂ)
local notation "ℬ" => L.sampleBorder y bg i side
variable {M A B C p : ℝ} {d : ℕ}
  {P : L.TargetFamily m B («Y»:=ι→ℂ)} {Q : β → Gaussian.Request ι d}
  [l.NeBot] (hc : L.FreezeContext M y bg)
attribute [local irreducible] sampleBorder
variable {j : Junction n (ι→ℂ)} {k : Fin (n+1)}
namespace Register
variable (R : L.Register bg y)

open Expansion
variable {R} {q : ℕ} {D : Tree n (ι→ℂ) q} {J : Set (ι→ℂ)} {c : ℂ}

omit [l.NeBot] in
theorem Limits.front (h : R.Limits D c) (hD : R.panel.Fits J D) (hi : i.val+1 ≤ q) (hj : j ∈ R.edge i.val) :
    Tendsto ((D.centralBranch (i.val+1)).root ∘ j.before) j.l (𝓝 c) := by
  let V := D.centralBranch (i.val+1)
  let G := Tree.crossingTerm j.after j.phase V
  have hV : R.panel.Fits J V := Tree.branch_fits hD hi
  let a := V.support.cut 0
  obtain ⟨d,hd,he⟩ := V.support.right_gap 0
  have hx : Expansion.Estimate j.l (re ∘ j.phase) (V.root ∘ j.before-∑ t ∈ a,G t) d := by
    have hv := hV.checked.2.1 j hj d
    rw [he] at hv
    exact hv
  have hl : Tendsto (V.root ∘ j.before-∑ t ∈ a,G t) j.l (𝓝 0) := Decays.tendsto ⟨d,hd,hx⟩ j.large
  have hn : Tendsto (∑ t ∈ a.erase 0,G t) j.l (𝓝 0) := by
    apply Decays.tendsto _ j.large
    refine Decays.sum ?_ (j.large.eventually_ge_atTop 0)
    intro t ht
    obtain ⟨hne,ht⟩ := Finset.mem_erase.mp ht
    obtain ⟨ht,hlt⟩ := Support.mem_cut.mp ht
    exact ⟨1,one_pos,h.exclude i hi j hj t ht (hlt.lt_of_ne hne) 1⟩
  have he : (∑ t ∈ a,G t) = (∑ t ∈ a.erase 0,G t) + G 0 := by
    by_cases he : 0 ∈ a
    · exact (Finset.sum_erase_add _ _ he).symm
    have hu : V.next 0=0 := hV.legal.unroll.1 0 (fun h => he (Support.mem_cut.mpr ⟨h,le_rfl⟩))
    have hg : G 0 = 0 := by ext x; simp [G,Tree.crossingTerm,hu]
    simp [he,hg]
  have hu : G 0 = (D.centralBranch i.val).root ∘ j.after := by
    ext x
    simp [G,V,Tree.crossingTerm,Expansion.weight,Tree.centralBranch_next D hi]
  have h₀ := h.edge i hi j hj
  rw [← hu] at h₀
  have ha : Tendsto (∑ t ∈ a,G t) j.l (𝓝 c) := by
    rw [he]
    change Tendsto (fun x => (∑ t ∈ a.erase 0,G t) x + G 0 x) j.l (𝓝 c)
    simpa only [zero_add] using hn.add h₀
  simpa only [V,Pi.sub_apply,sub_add_cancel,zero_add] using hl.add ha

theorem Limits.observed {D : Tree n (ι→ℂ) (n+1)} (h : R.Limits D c) (hD : R.panel.Fits J D) :
    (R.observed hc).Limits D c := by
  refine ⟨?_,h.edge,h.exclude⟩
  rintro k hk s (hs|⟨j,hj,side,hb,rfl⟩|⟨i,j,hj,he,hk',side,ha,rfl⟩)
  · exact h.active k hk s hs
  · exact .of_forall fun _ => h.front hD hk hj
  have hl := h.edge i i.isLt j hj
  rw [← he] at hl
  exact .of_forall fun _ => hl

end Register
end Hilbert16.Flags.Layout







