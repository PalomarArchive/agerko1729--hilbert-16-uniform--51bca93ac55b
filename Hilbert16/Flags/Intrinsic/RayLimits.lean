module

public import Hilbert16.Flags.Intrinsic.RegisterTriple

@[expose] public section

/-! Forward rays are sampled with enough delay to cover all
the finite trims in a prescribed cleared tree. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
  [l.NeBot] {D : Tree n (ι→ℂ) (n+1)} {J : Set (ι→ℂ)} {c : ℂ}
attribute [local irreducible] sampleBorder Moving.points

namespace RaySet
variable (P : L.RaySet bg y)
structure Limited (D : Tree n (ι→ℂ) (n+1)) (c : ℂ) : Prop where
  active : ∀ i,(P.sight i).Reaches (D.centralBranch (i.val+1)).root c
  flank : ∀ i,Tendsto ((D.centralBranch i.val).root ∘ P.X i.val) (P.T.flank i 0) (𝓝 c) ∧
    ∀ t ∈ (D.centralBranch (i.val+1)).support.set,t < 0 → ∀ d,Expansion.Estimate
      (P.T.flank i 0) (fun x => (P.W i x).re)
      (Tree.crossingTerm (P.X i.val) (P.W i) (D.centralBranch (i.val+1)) t) d

variable {q v : ℕ}
local notation "T" => P.T.delay q
local notation "S" => P.T.delay v

theorem delay_limited (hv : q+2*D.trimCost ≤ v) (hc : D.Cleared J 0)
    (ht : (T).Traversal P.W P.X J D) (hs : (T).SidePhase P.W)
    (he : (T).EdgeError P.W P.X 0 D le_rfl)
    (hz : Tendsto (fun x => D.centerValue (P.X 0 x).2) ((T).points 0 ((T).zone 0)) (𝓝 c)) :
    (P.delay v).Limited D c := by
  have hk := ht.active_centers hc hs he hz
  constructor
  · intro i
    refine (hk.branch i.isLt).1.mono fun e h => ?_
    have hu : (S).points 0 (P.T.active i e) ≤ (T).points (2*D.trimCost) (P.T.active i e) := by
      rw [Moving.delay_points,Moving.delay_points,add_zero]
      exact P.T.later hv
    exact h.mono_left hu
  intro i
  have hu (k : ℕ) (hl : k ≤ 2*D.trimCost) : (S).flank i 0 ≤ (T).flank i k := by
    rw [Moving.delay_flank,Moving.delay_flank,add_zero]
    exact P.T.flank_later i (by omega)
  have hn := (ht.exclude hs hc).branch i.isLt
  obtain ⟨K,hK,hw⟩ := ht.ends
  have hf : Tendsto (fun x => (D.centralBranch (i.val+1)).centerValue (P.X 0 x).2)
      ((T).points 0 ((T).zone 0)) (𝓝 c) := by rw [Tree.centralBranch_value _ i.isLt];exact hz
  have ha := (hk.branch i.isLt).flank_child (hc.zero_branch i.isLt) (hw.mem.mono fun _ h => hK h) hf
  rw [Tree.centralBranch_next _ i.isLt] at ha
  refine ⟨ha.mono_left (hu _ le_rfl),fun t h₁ h₂ d => ?_⟩
  obtain ⟨C,hC⟩ := hn.1 t h₁ h₂ d
  exact ⟨C,hC.filter_mono (hu _ (by omega))⟩

variable {H : Set (L.RaySet bg y)}

theorem inner_limits (h : ∀ P ∈ H,P.Limited D c) : (inner H).Limits D c := by
  constructor
  · rintro i _ _ ⟨P,hp,rfl⟩;exact (h P hp).active i
  · rintro i _ _ ⟨P,hp,j,hj,s,hs,_,rfl⟩
    have : j=i := Fin.ext hj
    subst j
    exact ((h P hp).flank i).1.mono_left hs
  rintro i _ _ ⟨P,hp,j,hj,s,hs,_,rfl⟩ t ht hv d
  have : j=i := Fin.ext hj
  subst j
  obtain ⟨C,hC⟩ := ((h P hp).flank i).2 t ht hv d
  exact ⟨C,hC.filter_mono hs⟩

end RaySet
end Hilbert16.Flags.Layout
