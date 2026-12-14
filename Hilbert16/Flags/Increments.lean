module

public import Hilbert16.Flags.Exponent

@[expose] public section

/-!
# Convolution and positive increments

Additive closure of a lexicographically nonnegative support
preserves left-finiteness at every prefix. Infinitely many positive
increments can have first coordinate zero. They must be treated
recursively before bounding the number of strictly positive first
coordinates.
-/

noncomputable section
open Set
open scoped Pointwise
namespace Hilbert16.Flags
open Exponent
namespace TreeSupport
variable {n : ℕ} {s t : Set (Exponent n)}

theorem cons_image (hs : TreeSupport s) (a : ℝ) : TreeSupport (cons a '' s) := by
  refine ⟨(LeftFinite.of_finite (finite_singleton a)).mono ?_, fun b => hs.mono ?_⟩
  · rintro _ ⟨_,⟨x,_,rfl⟩,rfl⟩
    simp
  · rintro x ⟨y,hy,he⟩
    have h : y = x := by simpa using congrArg tail he
    exact h ▸ hy

theorem add (hs : TreeSupport s) (ht : TreeSupport t) : TreeSupport (s + t) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨(hs.1.add ht.1).mono ?_, fun a => ?_⟩
    · rintro _ ⟨_,⟨x,hx,y,hy,rfl⟩,rfl⟩
      exact ⟨head x,mem_image_of_mem _ hx,head y,mem_image_of_mem _ hy,rfl⟩
    · let I := Finset.antidiagonal hs.1.isWF.isPWO ht.1.isWF.isPWO a
      have H : TreeSupport (⋃ p ∈ (I : Set (ℝ × ℝ)), fiber s p.1 + fiber t p.2) :=
        biUnion I.finite_toSet fun p _ => ih (hs.2 p.1) (ht.2 p.2)
      apply H.mono
      rintro x ⟨y,hy,z,hz,he⟩
      change y+z = cons a x at he
      have hp : (head y,head z) ∈ I := Finset.mem_antidiagonal.mpr
        ⟨mem_image_of_mem _ hy,mem_image_of_mem _ hz,congrArg head he⟩
      exact mem_iUnion₂.mpr ⟨(head y,head z),hp,tail y,mem_fiber hy,
        tail z,mem_fiber hz,by simpa using congrArg tail he⟩

theorem finite_pairs (hs : TreeSupport s) (ht : TreeSupport t) (x : Exponent n) :
    {p : Exponent n × Exponent n | p.1 ∈ s ∧ p.2 ∈ t ∧ p.1 + p.2 = x}.Finite :=
  (Finset.antidiagonal hs.isPWO ht.isPWO x).finite_toSet.subset
    (fun _ hp => Finset.mem_antidiagonal.mpr hp)

private theorem peel {u : Set (Exponent (n+1))} {δ : ℝ}
    (h : ∀ x ∈ u, head x = 0 ∨ δ ≤ head x) {z : Exponent (n+1)}
    (hz : z ∈ AddSubmonoid.closure u) :
    (head z = 0 ∧ tail z ∈ AddSubmonoid.closure (fiber u 0)) ∨
      ∃ x ∈ u, ∃ y ∈ AddSubmonoid.closure u, δ ≤ head x ∧ z = x+y := by
  induction hz using AddSubmonoid.closure_induction_left with
  | zero => exact .inl ⟨rfl,AddSubmonoid.zero_mem _⟩
  | add_left x hx y hy ih =>
    rcases h x hx with hx0 | hd
    · rcases ih with ⟨hy0,ht⟩ | ⟨v,hv,w,hw,hv',rfl⟩
      · have hxt : tail x ∈ fiber u 0 := hx0 ▸ mem_fiber hx
        exact .inl ⟨by simp [hx0,hy0],
          AddSubmonoid.add_mem _ (AddSubmonoid.subset_closure hxt) ht⟩
      · exact .inr ⟨v,hv,x+w,AddSubmonoid.add_mem _ (AddSubmonoid.subset_closure hx) hw,
          hv',add_left_comm _ _ _⟩
    · exact .inr ⟨x,hx,y,hy,hd,rfl⟩

theorem closure (hs : TreeSupport s) (hp : ∀ x ∈ s, 0 ≤ x) :
    TreeSupport (AddSubmonoid.closure s : Set (Exponent n)) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    have hm (x) (hx : x ∈ s) : 0 ≤ head x := by
      by_contra! h
      exact (hp x hx).not_gt (Exponent.lt_iff.mpr (.inl h))
    have ht (x) (hx : x ∈ fiber s 0) : 0 ≤ x := by
      by_contra! h
      have hh : cons 0 x < cons 0 0 := cons_lt_cons.mpr (.inr ⟨rfl,h⟩)
      rw [cons_zero] at hh
      exact (hp _ hx).not_gt hh
    let C := AddSubmonoid.closure s
    let Z := cons 0 '' (AddSubmonoid.closure (fiber s 0) : Set (Exponent n))
    have hZ : TreeSupport Z := (ih (hs.2 0) ht).cons_image 0
    obtain ⟨δ,hδ,hd⟩ := hs.1.gap
    have hsplit (x) (hx : x ∈ s) : head x = 0 ∨ δ ≤ head x := by
      rcases (hm x hx).eq_or_lt with he | hlt
      · exact .inl he.symm
      · exact .inr (hd _ (mem_image_of_mem _ hx) hlt)
    have hnn (x) (hx : x ∈ C) : 0 ≤ head x := by
      induction hx using AddSubmonoid.closure_induction_left with
      | zero => exact le_rfl
      | add_left a ha b _ hb => exact add_nonneg (hm a ha) hb
    let Q (k : ℕ) := {x ∈ (C : Set (Exponent (n+1))) | head x < k*δ}
    have hQ (k : ℕ) : TreeSupport (Q k) := by
      induction k with
      | zero =>
        apply hZ.mono
        rintro x ⟨hx,hb⟩
        simp only [Nat.cast_zero,zero_mul] at hb
        exact ((hnn x hx).not_gt hb).elim
      | succ k hk =>
        apply (hZ.union (hs.add hk)).mono
        rintro x ⟨hx,hb⟩
        rcases peel hsplit hx with ⟨hx0,hxt⟩ | ⟨v,hv,w,hw,hv',rfl⟩
        · exact .inl ⟨tail x,hxt,by rw [← hx0,cons_head_tail]⟩
        · refine .inr ⟨v,hv,w,⟨hw,?_⟩,rfl⟩
          simp only [head_add,Nat.cast_add,Nat.cast_one,add_mul,one_mul] at hb
          linarith
    have big (M : ℝ) : ∃ k : ℕ, M < k*δ := by
      obtain ⟨k,hk⟩ := exists_nat_gt (M / δ)
      exact ⟨k,(div_lt_iff₀ hδ).mp hk⟩
    refine ⟨fun M => ?_,fun a => ?_⟩
    · obtain ⟨k,hk⟩ := big M
      refine ((hQ k).1 M).subset ?_
      rintro _ ⟨⟨x,hx,rfl⟩,hx'⟩
      exact ⟨⟨x,⟨hx,lt_of_le_of_lt hx' hk⟩,rfl⟩,hx'⟩
    · obtain ⟨k,hk⟩ := big a
      exact ((hQ k).2 a).mono (fun x hx => ⟨hx,hk⟩)

end TreeSupport
end Hilbert16.Flags
