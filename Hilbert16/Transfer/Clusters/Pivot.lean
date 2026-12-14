module

public import Hilbert16.Transfer.Clusters.Family

@[expose] public section

/-! Delete the two extreme limiting charges. The choice of
decomposition is independent of the slope and every cutoff. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}

def Flat (l : List Charge) : Prop := ∀ a ∈ l, ∀ b ∈ l, a.1 = b.1

structure Pivot (l : List Charge) where
  low : Charge
  high : Charge
  tail : List Charge
  perm : l.Perm (low::high::tail)
  lt : low.1 < high.1
  min : ∀ a ∈ l, low.1 ≤ a.1
  max : ∀ a ∈ l, a.1 ≤ high.1

def pivot (h : ¬Flat l) : Pivot l := by
  classical
  apply Classical.choice
  have hl : l.toFinset.Nonempty := by
    cases l with
    | nil => simp [Flat] at h
    | cons v w => simp
  obtain ⟨a,ha,hm⟩ := Finset.exists_min_image l.toFinset Prod.fst hl
  obtain ⟨b,hb,hM⟩ := Finset.exists_max_image l.toFinset Prod.fst hl
  simp only [List.mem_toFinset] at ha hb hm hM
  have hh : a.1 < b.1 := by
    by_contra! e
    exact h fun u hu v hv => le_antisymm ((hM u hu).trans (e.trans (hm v hv))) ((hM v hv).trans (e.trans (hm u hu)))
  obtain ⟨k,hk⟩ := separate ha hb (fun h => hh.ne (congrArg Prod.fst h.symm))
  exact ⟨⟨a,b,k,hk,hh,hm,hM⟩⟩

namespace Pivot
variable (p : Pivot l)

lemma low_mem : p.low ∈ l := p.perm.mem_iff.mpr (by simp)
lemma high_mem : p.high ∈ l := p.perm.mem_iff.mpr (by simp)
lemma length : l.length = p.tail.length+2 := p.perm.length_eq
lemma short (a : Charge) : (a::p.tail).length < l.length := by rw [p.length,List.length_cons]; omega

lemma left : (p.low::p.tail).Subperm l :=
  (List.Sublist.cons_cons _ (List.sublist_cons_self _ _)).subperm.trans p.perm.symm.subperm

lemma right : (p.high::p.tail).Subperm l := List.subperm_cons_self.trans p.perm.symm.subperm

def den (c : ℂ) := value p.high c - value p.low c

def cut (c : ℂ) (f : List Charge → ℂ) := (f (p.low::p.tail)-f (p.high::p.tail))/p.den c

lemma identity (he : p.den c ≠ 0) : kernel l (c,z) = p.cut c (fun k => kernel k (c,z)) := by
  rw [cut,eq_div_iff he,mul_comm,Cluster.perm p.perm]
  exact delete _ _ _ _ _

end Pivot

open scoped Classical in
def projector (q : List Charge) (c : ℂ) (l : List Charge) : ℂ :=
  if h : Flat l then if l=q then 1 else 0
  else let p := pivot h
       (projector q c (p.low::p.tail)-projector q c (p.high::p.tail))/p.den c
termination_by l.length
decreasing_by all_goals apply Pivot.short

lemma flat_eq (q : List Charge) (c : ℂ) (h : Flat l) :
    projector q c l = if l=q then 1 else 0 := by rw [projector,dite_eq_left h]

lemma split_eq (q : List Charge) (c : ℂ) (h : ¬Flat l) :
    projector q c l = (pivot h).cut c (projector q c) := by rw [projector,dite_eq_right h]; rfl

lemma projector_zero (q : List Charge) (c : ℂ) (he : ¬q.Subperm l) : projector q c l = 0 := by
  induction l using (measure List.length).wf.induction with
  | h l ih =>
    by_cases h : Flat l
    · rw [flat_eq q c h,ite_eq_right (by rintro rfl; exact he (.refl _))]
    let p := pivot h
    rw [split_eq q c h]
    change p.cut _ _ = _
    rw [Pivot.cut,ih _ (p.short _) (fun hv => he (hv.trans p.left)),
      ih _ (p.short _) (fun hv => he (hv.trans p.right)),sub_self,zero_div]

def residue (s : Finset (List Charge)) (c z : ℂ) (l : List Charge) :=
  kernel l (c,z) - ∑ q ∈ s, projector q c l * kernel q (c,z)

lemma residue_flat {s : Finset (List Charge)} (he : l ∈ s) (h : Flat l) :
    residue s c z l = 0 := by simp [residue,flat_eq _ _ h,he]

lemma residue_split {s : Finset (List Charge)} (h : ¬Flat l) (he : (pivot h).den c ≠ 0) :
    residue s c z l = (pivot h).cut c (residue s c z) := by
  unfold residue
  rw [(pivot h).identity he]
  simp only [split_eq _ c h,Pivot.cut,div_mul_eq_mul_div,sub_mul,← Finset.sum_div,Finset.sum_sub_distrib]
  ring

end Hilbert16.Transfer.Cluster

