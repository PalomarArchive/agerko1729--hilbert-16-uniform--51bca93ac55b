module

public import Hilbert16.Flags.LayerRoot

@[expose] public section

/-! Finite successive interpolations, with an optional
last level whose own field is used out to the side. -/

noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.Layout
variable {n : ℕ} (χ : Fin (n+1) → ℂ → ℝ) (s : Fin (n+1) → ℂ → ℂ) (h : ℂ → ℂ)
  (u : ℕ) (i : Fin (n+1)) {z : ℂ}

def mixture (a : ℂ → ℝ) (f g : ℂ → ℂ) (t : ℂ) := g t + a t • (f t-g t)

def stageBlend : ℕ → ℂ → ℂ
  | 0 => h
  | k+1 => if hk : k < n+1 then
    if k < u then s ⟨k,hk⟩ else mixture (χ ⟨k,hk⟩) (s ⟨k,hk⟩) (stageBlend k)
    else stageBlend k

def fullBlend := stageBlend χ s h u (n+1)

def lowerField (s : Fin (n+1) → ℂ → ℂ) (h : ℂ → ℂ) (i : Fin (n+1)) :=
  if i = 0 then h else s (prev i)

lemma stageBlend_next (hi : u ≤ i.val) :
    stageBlend χ s h u (i.val+1) = mixture (χ i) (s i) (stageBlend χ s h u i.val) := by
  rw [stageBlend,dite_eq_left i.isLt,ite_eq_right hi.not_gt]

lemma stageBlend_end (hi : i.val < u) :
    stageBlend χ s h u (i.val+1) = s i := by
  rw [stageBlend,dite_eq_left i.isLt,ite_eq_left hi]

lemma stageBlend_one (hi : χ i =ᶠ[𝓝 z] 1) : stageBlend χ s h u (i.val+1) =ᶠ[𝓝 z] s i := by
  rcases lt_or_ge i.val u with ht|ht
  · rw [stageBlend_end _ _ _ _ _ ht]
  rw [stageBlend_next _ _ _ _ _ ht]
  filter_upwards [hi] with w hw
  simp only [mixture,hw,Pi.one_apply,one_smul];abel

lemma stageBlend_zero (hi : u ≤ i.val) (hχ : χ i =ᶠ[𝓝 z] 0) :
    stageBlend χ s h u (i.val+1) =ᶠ[𝓝 z] stageBlend χ s h u i.val := by
  rw [stageBlend_next _ _ _ _ _ hi]
  filter_upwards [hχ] with w hw
  simp only [mixture,hw,Pi.zero_apply,zero_smul,add_zero]

lemma fullBlend_stop {k : ℕ} (hk : u ≤ k) (hk' : k ≤ n+1)
    (hs : ∀ j,k ≤ j.val → χ j =ᶠ[𝓝 z] 0) :
    fullBlend χ s h u =ᶠ[𝓝 z] stageBlend χ s h u k := by
  have hh (t : ℕ) (ht : k ≤ t) : t ≤ n+1 → stageBlend χ s h u t =ᶠ[𝓝 z] stageBlend χ s h u k := by
    induction t,ht using Nat.le_induction with
    | base => exact fun _ => .rfl
    | succ t ht ih =>
      intro hu
      let j : Fin (n+1) := ⟨t,by omega⟩
      exact (stageBlend_zero χ s h u j (hk.trans ht) (hs j ht)).trans (ih (by omega))
  exact hh _ hk' le_rfl

variable {χ i}
def Highest (χ : Fin (n+1) → ℂ → ℝ) (z : ℂ) (i : Fin (n+1)) :=
  ¬ χ i =ᶠ[𝓝 z] 0 ∧ ∀ j,i < j → χ j =ᶠ[𝓝 z] 0

lemma highest_cases (χ : Fin (n+1) → ℂ → ℝ) (z : ℂ) :
    (∀ i,χ i =ᶠ[𝓝 z] 0) ∨ ∃ i,Highest χ z i := by
  classical
  let t := Finset.univ.filter fun i => ¬χ i =ᶠ[𝓝 z] 0
  by_cases ht : t.Nonempty
  · refine Or.inr ⟨t.max' ht,(Finset.mem_filter.mp (Finset.max'_mem t ht)).2,fun j hj => ?_⟩
    by_contra h
    exact hj.not_ge (Finset.le_max' t _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  exact Or.inl fun i => by_contra fun he => ht ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩

lemma fullBlend_own (hs : ∀ j,i < j → χ j =ᶠ[𝓝 z] 0) :
    fullBlend χ s h (i.val+1) =ᶠ[𝓝 z] s i := by
  have hh := fullBlend_stop χ s h (i.val+1) le_rfl i.isLt hs
  rwa [stageBlend_end _ _ _ _ _ (Nat.lt_succ_self i.val)] at hh

lemma Highest.inner (hg : Highest χ z i) (ha : u ≤ i.val+1) (hi : χ i =ᶠ[𝓝 z] 1) :
    fullBlend χ s h u =ᶠ[𝓝 z] s i :=
  (fullBlend_stop χ s h u ha i.isLt hg.2).trans (stageBlend_one _ _ _ _ _ hi)

lemma Highest.between (hg : Highest χ z i) (ha : u ≤ i.val) (hl : i ≠ 0 → χ (prev i) =ᶠ[𝓝 z] 1) :
    fullBlend χ s h u =ᶠ[𝓝 z] mixture (χ i) (s i) (lowerField s h i) := by
  have ht := fullBlend_stop χ s h u (ha.trans (Nat.le_succ _)) i.isLt hg.2
  rw [stageBlend_next _ _ _ _ _ ha] at ht
  have hv : stageBlend χ s h u i.val =ᶠ[𝓝 z] lowerField s h i := by
    by_cases he : i=0
    · rw [he,Fin.val_zero,stageBlend,lowerField,ite_eq_left rfl]
    have hi : 0 < i.val := Fin.pos_iff_ne_zero.mpr he
    rw [show i.val = (prev i).val+1 by change _ = (i.val-1)+1;omega,lowerField,ite_eq_right he]
    exact stageBlend_one _ _ _ _ _ (hl he)
  filter_upwards [ht,hv] with w ht hv
  rw [ht,mixture,mixture,hv]

end Hilbert16.Flags.Layout


