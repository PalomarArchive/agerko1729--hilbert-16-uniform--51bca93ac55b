module

public import Hilbert16.Flags.TraversalDelay
public import Hilbert16.Flags.CenterLimits

@[expose] public section

/-! At the moving side only the zero-order tail, with some
positive surplus, is needed along the zero branch. -/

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


def EdgeError (k : ℕ) : {q : ℕ} → Tree n Y q → (q ≤ n+1) → Prop
  | 0,_,_ => True
  | q+1,D,h => Tendsto (Tree.crossingError (X (q+1)) (X q) (W (top h)) D 0) (T.flank (top h) k) (𝓝 0) ∧
    EdgeError k (D.next 0) ((Nat.le_succ _).trans h)

variable {T W X} {b : q ≤ n+1}

theorem EdgeError.later (h : T.EdgeError W X k D b) (hk : k ≤ d) : T.EdgeError W X d D b := by
  induction q with
  | zero => trivial
  | succ q ih => exact ⟨h.1.mono_left (T.flank_later _ hk),ih h.2⟩

theorem Adjacent.delay (h : T.Adjacent X k D b) : (T.delay k).Adjacent X 0 D b := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨?_, ih h.2⟩
    rw [T.delay_flank,add_zero]
    exact h.1

theorem CenterLimits.shift {c : ℂ} (h : (T.delay k).CenterLimits X d c D b) : T.CenterLimits X (k+d) c D b := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨?_,ih h.2⟩
    filter_upwards [h.1] with δ he
    rwa [T.delay_points] at he

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y]

lemma cut_at_origin {D : Tree n Y (q+1)} (h : D.Legal J) (h₀ : D.support.set ⊆ Ici 0) (i : Fin (n+1)) :
    Tree.crossingError (X (q+1)) (X q) (W i) D 0 = D.root ∘ X (q+1) - (D.next 0).root ∘ X q := by
  change _ - ∑ t ∈ D.support.cut 0,Tree.crossingTerm (X q) (W i) D t = _
  have hu : D.support.cut 0 ⊆ {0} := by
    intro t ht
    obtain ⟨ht,he⟩ := Support.mem_cut.mp ht
    exact Finset.mem_singleton.mpr (he.antisymm (h₀ ht))
  rw [Finset.sum_subset hu (fun t ht hn => ?_),Finset.sum_singleton]
  · ext x; simp [Tree.crossingTerm,weight]
  have ht : t = 0 := Finset.mem_singleton.mp ht
  have hh : t ∉ D.support.set := fun he => hn (Support.mem_cut.mpr ⟨he,ht.le⟩)
  rw [Tree.crossingTerm,h.unroll.1 _ hh,Tree.zero_root]
  ext; simp

theorem Excluded.adjacent (h : T.Excluded W X k D b) (hp : T.SidePhase W)
    (he : T.EdgeError W X k D b) (hl : D.Legal J) : T.Adjacent X k D b := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨?_, ih h.2 he.2 (hl.unroll.2 0)⟩
    let i := top b
    let I := (D.support.cut 0).filter (fun t => t < 0)
    have hh : ∀ t ∈ I,Tendsto (Tree.crossingTerm (X q) (W i) D t) (T.flank i k) (𝓝 0) := by
      intro t ht
      obtain ⟨ht,hu⟩ := Finset.mem_filter.mp ht
      have hv : Decays _ _ _ := ⟨1,one_pos,h.1 t (Support.mem_cut.mp ht).1 hu 1⟩
      exact hv.tendsto (hp.large i k)
    have h₁ := tendsto_finsetSum I hh
    rw [Finset.sum_const_zero] at h₁
    have h₂ : Tendsto (Tree.crossingError (X (q+1)) (X q) (W i) D.trim 0) (T.flank i k) (𝓝 0) := by
      rw [Tree.crossingError_trim]
      have hv := he.1.add h₁
      rw [zero_add] at hv
      refine hv.congr' (.of_forall fun x => ?_)
      simp only [Pi.add_apply,Finset.sum_apply,i,I]
    rw [cut_at_origin hl.trim (fun _ hx => hx.2),Tree.trim_root,Tree.trim_center,Tree.trim_root] at h₂
    exact h₂

theorem Traversal.active_centers [m.NeBot] {D : Tree n Y (n+1)} (h : T.Traversal W X J D)
    (hc : D.Cleared J 0) (hp : T.SidePhase W) (he : T.EdgeError W X 0 D le_rfl)
    {c : ℂ} (hz : Tendsto (fun x => D.centerValue (X 0 x).2) (T.points 0 (T.zone 0)) (𝓝 c)) :
    T.CenterLimits X (2*D.trimCost) c D le_rfl := by
  have hs := (h.exclude hp hc).adjacent hp (he.later (Nat.zero_le _)) h.legal
  have hu := (h.delay D.trimCost).centers hc hs.delay (hz.mono_left (T.delay_le _ _ _))
  rw [two_mul]
  exact hu.shift

end Hilbert16.Flags.Layout.Moving
