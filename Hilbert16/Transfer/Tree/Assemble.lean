module

public import Hilbert16.Transfer.Tree.Index

@[expose] public section

/-! Cut back an overshooting finite estimate at the
requested rate, using slower growth of all its children. -/

noncomputable section

namespace Hilbert16.Flags.Layout.Moving

open Set Filter Topology Gluing

variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}


open Transfer
variable {q : ℕ} {Y : Type} {ord : β × ℂ → Y} {S : Support}
  {V : Point n Y → ℂ} {H : ℝ → Tree n Y q} {hq : q+1 ≤ n+1}
variable {I : Type*} (a : Transfer.Index I) (D : I → Tree n Y q)
  [m.NeBot] [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J K : Set Y}

theorem fits_index_row (ho : T.OnBand ord K 0) (hk : K ⊆ J) (hl : ∀ u, (D u).Legal J)
    (hf : ∀ u, T.Fits ord (D u) ((Nat.le_succ _).trans hq))
    (hr : T.RowRegular (top hq) (T.eval ord V))
    (ha : ∀ d : ℝ, ∀ ε ∈ Ioc (0:ℝ) 1, ∃ s : Finset I, a.cut d ⊆ s ∧
      Expansion.Estimate (T.points 0 (T.collar (top hq) ε)) (T.re (top hq))
        (T.eval ord V - ∑ u ∈ s, Expansion.weight (T.Z (top hq)) (-(a.rate u)) * T.eval ord (D u).root) d) :
    T.Fits ord (a.node D V) hq := by
  classical
  refine ⟨hr,fun t => ?_,fun d ε he => ?_⟩
  · unfold Transfer.Index.next
    split
    · exact hf _
    exact T.fits_zero _ _
  let i := top hq
  let Q := fun u => Expansion.weight (T.Z i) (-(a.rate u)) * T.eval ord (D u).root
  let l' := T.points 0 (T.collar i ε)
  obtain ⟨s,hs,hg⟩ := ha d ε he
  have ht : Expansion.Estimate l' (T.re i) (∑ u ∈ s \ a.cut d, Q u) d := by
    refine Expansion.Estimate.sum fun u hu => ?_
    have hd := lt_of_not_ge fun hd => (Finset.mem_sdiff.mp hu).2 ((a.mem_cut _ _).mpr hd)
    have h := T.child_subexp (hq := hq) (hf u) (hl u) hk ho he
    have hh : Expansion.Estimate l' (T.re i) (Expansion.weight (T.Z i) (-(a.rate u))) (a.rate u) :=
      Expansion.weight_bound (Eventually.of_forall fun _ => le_rfl)
    rw [show Q u = T.eval ord (D u).root * Expansion.weight (T.Z i) (-(a.rate u)) from mul_comm _ _]
    exact hh.mul_subexponential h hd
  have hh := hg.add ht
  rw [T.partialSum_index]
  change Expansion.Estimate l' _ (T.eval ord V - ∑ u ∈ a.cut d, Q u) d
  change Expansion.Estimate l' _ (T.eval ord V - ∑ u ∈ s, Q u + ∑ u ∈ s \ a.cut d, Q u) d at hh
  rwa [← Finset.sum_sdiff hs,add_comm (∑ u ∈ s \ a.cut d, Q u),sub_add_eq_sub_sub,sub_add_cancel] at hh

theorem fits_index (ho : T.OnBand ord K 0) (hk : K ⊆ J) (hl : ∀ u, (D u).Legal J)
    (hf : ∀ u, T.Fits ord (D u) ((Nat.le_succ _).trans hq))
    (hr : T.Regular (top hq) 0 (T.zone (top hq)) (T.eval ord V))
    (ha : ∀ d : ℝ, ∀ ε ∈ Ioc (0:ℝ) 1, ∃ s : Finset I, a.cut d ⊆ s ∧
      Expansion.Estimate (T.points 0 (T.collar (top hq) ε)) (T.re (top hq))
        (T.eval ord V - ∑ u ∈ s, Expansion.weight (T.Z (top hq)) (-(a.rate u)) * T.eval ord (D u).root) d) :
    T.Fits ord (a.node D V) hq := by
  exact T.fits_index_row a D ho hk hl hf hr.row ha

theorem fits_single_row (ho : T.OnBand ord K 0) (hk : K ⊆ J) {D : Tree n Y q} (hl : D.Legal J)
    (hf : T.Fits ord D ((Nat.le_succ _).trans hq))
    (hr : T.RowRegular (top hq) (T.eval ord V)) (t : ℝ)
    (he : T.eval ord V = Expansion.weight (T.Z (top hq)) (-t) * T.eval ord D.root) :
    T.Fits ord ((Index.single t).node (fun _ => D) V) hq := by
  refine T.fits_index_row _ _ ho hk (fun _ => hl) (fun _ => hf) hr fun _ _ _ => ?_
  refine ⟨Finset.univ,Finset.subset_univ _,0,?_⟩
  simp [Index.single,he,Real.exp_nonneg]

theorem fits_single (ho : T.OnBand ord K 0) (hk : K ⊆ J) {D : Tree n Y q} (hl : D.Legal J)
    (hf : T.Fits ord D ((Nat.le_succ _).trans hq))
    (hr : T.Regular (top hq) 0 (T.zone (top hq)) (T.eval ord V)) (t : ℝ)
    (he : T.eval ord V = Expansion.weight (T.Z (top hq)) (-t) * T.eval ord D.root) :
    T.Fits ord ((Index.single t).node (fun _ => D) V) hq := by
  exact T.fits_single_row ho hk hl hf hr.row t he

end Hilbert16.Flags.Layout.Moving
