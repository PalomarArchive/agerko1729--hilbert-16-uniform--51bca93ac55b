module

public import Hilbert16.Flags.Taper
public import Hilbert16.Flags.StageBlend

@[expose] public section

/-! At most one junction can contribute in a neighborhood
of a sample. Its two fields are active on the overlap. -/

noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.Layout
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
    (a : α) (b : Fin (n+1) → ℂ → ℂ) (ε A B p : ℝ) (z : ℂ)

def gates (i : Fin (n+1)) := L.taper a b i ε
structure Tapers : Prop where
  gates : ∀ i,L.TaperAt a b i ε B z
  within : ∀ i,z ∈ L.targetCore a b B i (ε/4) → z ∈ L.targetZone a b A B p i
  nested : ∀ i j,i < j → z ∈ L.targetZone a b A B p j → z ∈ L.targetCore a b B i (5*ε)

variable {L a b ε A B p z} {i j : Fin (n+1)}
local notation "χ" => L.gates a b ε
local notation "Z" => L.targetZone a b A B p
local notation "S" => L.targetActive a b A B p
local notation "R" => L.targetCore a b B
variable (h : L.Tapers a b ε A B p z) (s : Fin (n+1) → ℂ → ℂ) (g : ℂ → ℂ)
include h

namespace Tapers
lemma out (hx : χ i =ᶠ[𝓝 z] 0) : z ∉ R i (5*ε) := fun hz =>
  zero_ne_one (hx.eq_of_nhds.symm.trans ((h.gates i).inside hz).eq_of_nhds : (0:ℝ)=1)

lemma enters (hx : ¬χ i =ᶠ[𝓝 z] 0) : z ∈ R i (ε/4) := by_contra fun hz => hx ((h.gates i).outside hz)

lemma lower (hz : z ∈ Z j) (hi : i < j) : χ i =ᶠ[𝓝 z] 1 := (h.gates i).inside (h.nested i j hi hz)

lemma highest (hm : Highest χ z i) : z ∈ R i (ε/4) ∧ z ∈ S i (5*ε) :=
  ⟨h.enters hm.1,h.within _ (h.enters hm.1),fun _ hj => h.out (hm.2 _ hj)⟩

lemma child (hz : z ∈ S i (5*ε)) (hi : i ≠ 0) (hc : ¬χ i =ᶠ[𝓝 z] 1) :
    z ∈ S (prev i) (5*ε) := by
  have hu := h.lower hz.1 (prev_lt hi)
  have hv : ¬χ (prev i) =ᶠ[𝓝 z] 0 := fun h => one_ne_zero (hu.eq_of_nhds.symm.trans h.eq_of_nhds : (1:ℝ)=0)
  refine ⟨h.within _ (h.enters hv),fun j hj => ?_⟩
  have hj' : i ≤ j := by change i.val-1 < j.val at hj;change i.val ≤ j.val;omega
  rcases hj'.eq_or_lt with rfl|hj
  · exact fun he => hc ((h.gates _).inside he)
  exact hz.2 j hj

lemma highest_belt (hm : Highest χ z i) (hc : ¬χ i =ᶠ[𝓝 z] 1) :
    z ∈ S i (5*ε) ∧ (i ≠ 0 → z ∈ S (prev i) (5*ε)) ∧
    L.rate a b i z.re * L.cosine a b i z ∈ Ico (ε/4) (5*ε) ∧
    1/4 ≤ |z.im| * L.rate a b i z.re ∧ χ i =ᶠ[𝓝 z] L.taperValue a b i ε := by
  obtain ⟨hr,hs⟩ := h.highest hm
  exact ⟨hs,fun hi => h.child hs hi hc,⟨hr.2,lt_of_not_ge fun ht => hc ((h.gates _).inside ⟨hr.1,ht⟩)⟩,(h.gates _).belt hm.1 hc⟩

lemma mixture_at (hm : Highest χ z i) {u : ℕ} (hu : u ≤ i.val) :
    fullBlend χ s g u =ᶠ[𝓝 z] mixture (χ i) (s i) (lowerField s g i) :=
  hm.between s g u hu (fun hi => h.lower (h.highest hm).2.1 (prev_lt hi))

lemma own (hz : z ∈ S i (ε/4)) : fullBlend χ s g (i.val+1) =ᶠ[𝓝 z] s i :=
  fullBlend_own _ _ (fun j hj => (h.gates j).outside (hz.2 j hj))

lemma active (hz : z ∈ Z i) (hm : ∀ j,i < j → χ j =ᶠ[𝓝 z] 0) : z ∈ S i (5*ε) :=
  ⟨hz,fun j hj => h.out (hm j hj)⟩

lemma gap (hz : z ∈ Z i) (hi : i ≠ 0) :
    fullBlend χ s g 0 =ᶠ[𝓝 z] fullBlend χ s g (i.val+1) ∨
    z ∈ S i (5*ε) ∧ z ∈ S (prev i) (5*ε) ∧ fullBlend χ s g (i.val+1) =ᶠ[𝓝 z] s i ∧
      fullBlend χ s g 0 =ᶠ[𝓝 z] mixture (χ i) (s i) (s (prev i)) := by
  by_cases hh : ∀ j,i < j → χ j =ᶠ[𝓝 z] 0
  · have hu := fullBlend_own s g hh
    have he := fullBlend_stop χ s g 0 (Nat.zero_le _) i.isLt hh
    by_cases hc : χ i =ᶠ[𝓝 z] 1
    · exact Or.inl (he.trans ((stageBlend_one _ _ _ _ _ hc).trans hu.symm))
    right
    have ha := h.active hz hh
    refine ⟨ha,h.child ha hi hc,hu,?_⟩
    rw [stageBlend_next _ _ _ _ _ (Nat.zero_le _)] at he
    have ht := stageBlend_one χ s g 0 (prev i) (h.lower hz (prev_lt hi))
    have hi' : 0 < i.val := Fin.pos_iff_ne_zero.mpr hi
    rw [show (prev i).val + 1 = i.val by change i.val-1+1 = _;omega] at ht
    filter_upwards [he,ht] with w he ht
    rw [he,mixture,mixture,ht]
  left
  obtain h₀|⟨j,hj⟩ := highest_cases χ z
  · exact (hh fun k _ => h₀ k).elim
  have ht : i < j := lt_of_not_ge fun h => hh fun k hk => hj.2 _ (h.trans_lt hk)
  exact (h.mixture_at s g hj (Nat.zero_le _)).trans (h.mixture_at s g hj ht).symm

end Tapers
end Hilbert16.Flags.Layout

