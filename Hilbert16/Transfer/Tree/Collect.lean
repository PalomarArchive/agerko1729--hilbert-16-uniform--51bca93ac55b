module

public import Hilbert16.Transfer.Tree.Sum

@[expose] public section

/-! A locally finite family of coefficient trees. At a
fixed parent value only finitely many trees contribute. -/

noncomputable section
namespace Hilbert16.Transfer

open Filter Set Topology Flags
variable {n q : ℕ} {Y : Type}

namespace Tree
variable {I : Type*} (F : I → Tree n Y (q+1))

structure Local : Prop where
  finite : ∀ d : ℝ, {i | ∃ t ∈ (F i).support.set, t ≤ d}.Finite

namespace Local
variable {F} (h : Local F)

def index (d : ℝ) := (h.finite d).toFinset

@[simp] lemma mem_index (d : ℝ) (i : I) : i ∈ h.index d ↔ ∃ t ∈ (F i).support.set, t ≤ d :=
  Set.Finite.mem_toFinset _

lemma mono_index {t d : ℝ} (hd : t ≤ d) : h.index t ⊆ h.index d := by
  intro i hi
  obtain ⟨u,hu,ht⟩ := (h.mem_index _ _).mp hi
  exact (h.mem_index _ _).mpr ⟨u,hu,ht.trans hd⟩

def parents : Support where
  set := ⋃ i, (F i).support.set
  finite d := by
    refine ((Support.unions (h.index d) (fun i => (F i).support)).finite d).subset ?_
    rintro t ⟨ht,hd⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp ht
    exact ⟨(Support.mem_unions _ _ _).mpr ⟨i,(h.mem_index _ _).mpr ⟨t,hi,hd⟩,hi⟩,hd⟩

lemma cut_subset (i : I) (d : ℝ) : (F i).support.cut d ⊆ h.parents.cut d := by
  intro t ht
  obtain ⟨hi,hd⟩ := Support.mem_cut.mp ht
  exact Support.mem_cut.mpr ⟨mem_iUnion_of_mem i hi,hd⟩

def children (t : ℝ) := sum (h.index t) fun i => (F i).next t

def collect (V : Point n Y → ℂ) : Tree n Y (q+1) := .step V h.parents h.children

lemma children_root (t : ℝ) (s : Finset I) (hs : h.index t ⊆ s)
    (ho : ∀ i, t ∉ (F i).support.set → (F i).next t = 0) :
    (h.children t).root = ∑ i ∈ s, ((F i).next t).root := by
  rw [children,sum_root]
  refine Finset.sum_subset hs fun i _ hi => ?_
  rw [ho _ (fun hu => hi ((h.mem_index _ _).mpr ⟨_,hu,le_rfl⟩)),zero_root]

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J : Set Y}

lemma legal_collect {V : Point n Y → ℂ} (hl : ∀ i, (F i).Legal J) : (h.collect V).Legal J := by
  refine ⟨fun t ht => sum_zero _ fun i _ => ?_,fun t => legal_sum _ fun i _ => (hl i).unroll.2 t⟩
  exact (hl i).unroll.1 t (fun hu => ht (mem_iUnion_of_mem i hu))

end Local
end Tree
end Hilbert16.Transfer

namespace Hilbert16.Flags.Layout.Moving

open Set Filter Topology Gluing

variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}


open Transfer
variable {q : ℕ} {Y : Type} {ord : β × ℂ → Y} {S : Support}
  {V : Point n Y → ℂ} {H : ℝ → Tree n Y q} {hq : q+1 ≤ n+1}
variable {I : Type*} (s : Finset I)

lemma eval_sum (D : I → Point n Y → ℂ) :
    T.eval ord (∑ i ∈ s, D i) = ∑ i ∈ s,T.eval ord (D i) := by
  funext x; simp [eval]

lemma partialSum_collect {D : I → Tree n Y (q+1)} {d : ℝ}
    (hS : ∀ u ∈ s, (D u).support.cut d ⊆ S.cut d)
    (ho : ∀ u ∈ s, ∀ t ∉ (D u).support.set, (D u).next t = 0)
    (hr : ∀ t ∈ S.cut d, (H t).root = ∑ u ∈ s, ((D u).next t).root) :
    T.partialSum ord i (S.cut d) H = ∑ u ∈ s, T.partialSum ord i ((D u).support.cut d) (D u).next := by
  have he : T.partialSum ord i (S.cut d) H = ∑ t ∈ S.cut d, ∑ u ∈ s,
      Expansion.weight (T.Z i) (-t) * T.eval ord ((D u).next t).root := by
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [hr _ ht,T.eval_sum,Finset.mul_sum]
  rw [he,Finset.sum_comm]
  refine Finset.sum_congr rfl fun u hu => ?_
  exact (T.off_cut (ho _ hu) (hS _ hu) (fun _ ht => (Support.mem_cut.mp ht).2)).symm

lemma Fits.unroll {T : L.Moving m A B U p drift} {D : Tree n Y (q+1)} (h : T.Fits ord D hq) :
    T.Fits ord (.step D.root D.support D.next) hq := by rw [D.step_eta]; exact h

variable [m.NeBot] [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J : Set Y}

theorem fits_sum {D : I → Tree n Y q} {h : q ≤ n+1}
    (hl : ∀ i ∈ s, (D i).Legal J) (hf : ∀ i ∈ s, T.Fits ord (D i) h) : T.Fits ord (Tree.sum s D) h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    rw [Tree.sum,Fits,FitsOn,T.eval_sum]
    refine ⟨RowRegular.sum (fun i hi => (hf i hi).row),
      fun t => ih (fun i hi => (hl i hi).unroll.2 t) (fun i hi => (hf i hi).unroll.2.1 t),fun d ε he => ?_⟩
    rw [T.partialSum_collect s (D := D) (S := Support.unions s fun i => (D i).support)
      (H := fun t => Tree.sum s fun i => (D i).next t) (fun i hi => Support.cut_subset s (fun i => (D i).support) hi d)
      (fun i hi => (hl i hi).unroll.1) (fun _ _ => Tree.sum_root _ _),← Finset.sum_sub_distrib]
    exact Expansion.Estimate.sum fun i hi => (hf i hi).unroll.2.2 d ε he

theorem fits_collect_row {D : I → Tree n Y (q+1)} (hc : Tree.Local D)
    (hl : ∀ i, (D i).Legal J) (hf : ∀ i, T.Fits ord (D i) hq)
    (hr : T.RowRegular (top hq) (T.eval ord V))
    (he : ∀ d : ℝ, ∀ ε ∈ Ioc (0:ℝ) 1, ∃ s : Finset I, hc.index d ⊆ s ∧
      Expansion.Estimate (T.points 0 (T.collar (top hq) ε)) (T.re (top hq))
        (T.eval ord V - ∑ u ∈ s,T.eval ord (D u).root) d) :
    T.Fits ord (hc.collect V) hq := by
  refine ⟨hr,fun t => T.fits_sum _ (fun i _ => (hl i).unroll.2 t)
    (fun i _ => (hf i).unroll.2.1 t),fun d ε hh => ?_⟩
  obtain ⟨s,hs,hb⟩ := he d ε hh
  rw [T.partialSum_collect s (D := D) (fun i _ => hc.cut_subset i d)
    (fun i _ => (hl i).unroll.1) (fun t ht => hc.children_root t s
      ((hc.mono_index (Support.mem_cut.mp ht).2).trans hs) (fun i => (hl i).unroll.1 t))]
  have ht := Expansion.Estimate.sum (s := s) (fun i _ => (hf i).unroll.2.2 d ε hh)
  rw [Finset.sum_sub_distrib] at ht
  simpa only [sub_add_sub_cancel] using hb.add ht

theorem fits_collect {D : I → Tree n Y (q+1)} (hc : Tree.Local D)
    (hl : ∀ i, (D i).Legal J) (hf : ∀ i, T.Fits ord (D i) hq)
    (hr : T.Regular (top hq) 0 (T.zone (top hq)) (T.eval ord V))
    (he : ∀ d : ℝ, ∀ ε ∈ Ioc (0:ℝ) 1, ∃ s : Finset I, hc.index d ⊆ s ∧
      Expansion.Estimate (T.points 0 (T.collar (top hq) ε)) (T.re (top hq))
        (T.eval ord V - ∑ u ∈ s,T.eval ord (D u).root) d) :
    T.Fits ord (hc.collect V) hq := by
  exact T.fits_collect_row hc hl hf hr.row he

end Hilbert16.Flags.Layout.Moving
