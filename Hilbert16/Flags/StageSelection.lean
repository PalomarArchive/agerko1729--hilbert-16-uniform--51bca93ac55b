module

public import Hilbert16.Flags.TaperCover

@[expose] public section

/-! Local alternatives at a protected stage. -/

noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.Layout
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
    (a : α) (b : Fin (n+1) → ℂ → ℂ) (ε A B p : ℝ) (z : ℂ)


variable {L a b ε A B p z} {i j : Fin (n+1)}
local notation "χ" => L.gates a b ε
local notation "Z" => L.targetZone a b A B p
local notation "S" => L.targetActive a b A B p
local notation "R" => L.targetCore a b B
variable (h : L.Tapers a b ε A B p z) (s : Fin (n+1) → ℂ → ℂ) (g : ℂ → ℂ)

variable {u : ℕ}
def Protected (L : Layout f l n) (a : α) (b : Fin (n+1) → ℂ → ℂ) (A B p : ℝ) (u : ℕ) (z : ℂ) :=
  u = 0 ∨ ∃ i : Fin (n+1),u = i.val+1 ∧ z ∈ L.targetZone a b A B p i

lemma mixture_near {F G : ℂ → ℂ} {q : ℂ → ℝ} {M : ℝ} {t : ℂ} (hq : q z ∈ Icc 0 1)
    (hF : ‖F z-t‖ ≤ M) (hG : ‖G z-t‖ ≤ M) : ‖mixture q F G z-t‖ ≤ M := by
  have he : mixture q F G z - t = (1-q z) • (G z - t) + q z • (F z-t) := by
    unfold mixture;module
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hq.2),Real.norm_of_nonneg hq.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left hG (sub_nonneg.mpr hq.2))
    (mul_le_mul_of_nonneg_left hF hq.1)).trans_eq (by ring)

include h
lemma Tapers.cases (hu : L.Protected a b A B p u z) :
    (u = 0 ∧ (∀ i,χ i =ᶠ[𝓝 z] 0) ∧ fullBlend χ s g u =ᶠ[𝓝 z] g) ∨
    (∃ i,z ∈ S i (5*ε) ∧ (u = i.val+1 ∨ Highest χ z i ∧ χ i =ᶠ[𝓝 z] 1) ∧ fullBlend χ s g u =ᶠ[𝓝 z] s i) ∨
    (∃ i,u ≤ i.val ∧ Highest χ z i ∧ ¬χ i =ᶠ[𝓝 z] 1 ∧
       fullBlend χ s g u =ᶠ[𝓝 z] mixture (χ i) (s i) (lowerField s g i)) := by
  by_cases hbig : ∀ j,u ≤ j.val → χ j =ᶠ[𝓝 z] 0
  · rcases hu with rfl|⟨i,rfl,hi⟩
    · exact Or.inl ⟨rfl,fun _ => hbig _ (Nat.zero_le _),fullBlend_stop _ _ _ _ le_rfl (Nat.zero_le _) hbig⟩
    exact Or.inr (Or.inl ⟨i,h.active hi hbig,Or.inl rfl,fullBlend_own s g hbig⟩)
  obtain h₀|⟨j,hj⟩ := highest_cases χ z
  · exact (hbig fun k _ => h₀ k).elim
  have ht : u ≤ j.val := le_of_not_gt fun h => hbig fun k hk => hj.2 _ (h.trans_le hk)
  by_cases hs : χ j =ᶠ[𝓝 z] 1
  · exact Or.inr (Or.inl ⟨j,(h.highest hj).2,Or.inr ⟨hj,hs⟩,hj.inner _ _ _ (ht.trans (Nat.le_succ _)) hs⟩)
  exact Or.inr (Or.inr ⟨j,ht,hj,hs,h.mixture_at s g hj ht⟩)

theorem Tapers.near {M : ℝ} (hM : 0 ≤ M)
    (hs : ∀ i,z ∈ S i (5*ε) → ‖s i z-g z‖ ≤ M) (hu : L.Protected a b A B p u z) :
    ‖fullBlend χ s g u z - g z‖ ≤ M := by
  obtain ⟨_,_,he⟩|⟨i,hi,_,he⟩|⟨i,_,hi,ht,he⟩ := h.cases s g hu
  · rw [he.eq_of_nhds,sub_self,norm_zero];exact hM
  · rw [he.eq_of_nhds];exact hs i hi
  rw [he.eq_of_nhds]
  have hm := h.highest_belt hi ht
  refine mixture_near (L.taper_range a b i ε z) (hs i hm.1) ?_
  unfold lowerField
  split
  · rw [sub_self,norm_zero];exact hM
  exact hs _ (hm.2.1 ‹i ≠ 0›)

end Hilbert16.Flags.Layout

