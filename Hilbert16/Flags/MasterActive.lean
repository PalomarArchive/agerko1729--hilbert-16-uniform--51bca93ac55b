module

public import Hilbert16.Flags.StageAxis
public import Hilbert16.Flags.DepthPower
public import Hilbert16.Flags.LayerDamping

@[expose] public section

/-! On the zone of a dependent level the master is either
controlled by a gate at least as high or by the lower row on
the overlap at this level. -/

noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.Layout
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
    {a : α} {b : Fin (n+1) → ℂ → ℂ} {ε A B p : ℝ} {z : ℂ} {i : Fin (n+1)}
local notation "χ" => L.gates a b ε
local notation "X" => L.targetActive a b A B p
variable (s : Fin (n+1) → ℂ → ℂ) (g : ℂ → ℂ)

lemma Tapers.master (h : L.Tapers a b ε A B p z) (hi : i ≠ 0) (hz : z ∈ L.targetZone a b A B p i) :
    (z ∈ X i (5*ε) ∧ z ∈ X (prev i) (5*ε) ∧ fullBlend χ s g 0 =ᶠ[𝓝 z] s (prev i)) ∨
      (∃ j,i ≤ j ∧ Highest χ z j) := by
  obtain h₀|⟨j,hj⟩ := highest_cases χ z
  · have ht := h.lower hz (prev_lt hi)
    exact (one_ne_zero (ht.eq_of_nhds.symm.trans (h₀ _).eq_of_nhds : (1:ℝ)=0)).elim
  rcases le_or_gt i j with he|he
  · exact Or.inr ⟨j,he,hj⟩
  have he' : j ≤ prev i := le_prev he
  have ht := h.lower hz (prev_lt hi)
  have hu : ¬j < prev i := fun hk => one_ne_zero (ht.eq_of_nhds.symm.trans (hj.2 _ hk).eq_of_nhds : (1:ℝ)=0)
  have hv := h.active hz (fun k hk => hj.2 k (he.trans hk))
  rw [le_antisymm he' (le_of_not_gt hu)] at hj
  exact Or.inl ⟨hv,(h.highest hj).2,hj.inner _ _ _ (Nat.zero_le _) ht⟩

lemma Tapers.stage (h : L.Tapers a b ε A B p z) (hz : z ∈ L.targetZone a b A B p i) :
    (z ∈ X i (5*ε) ∧ fullBlend χ s g (i.val+1) =ᶠ[𝓝 z] s i) ∨
      (∃ j,i < j ∧ Highest χ z j ∧ fullBlend χ s g (i.val+1) =ᶠ[𝓝 z] fullBlend χ s g 0) := by
  by_cases hu : ∀ j,i < j → χ j =ᶠ[𝓝 z] 0
  · exact Or.inl ⟨h.active hz hu,fullBlend_own _ _ hu⟩
  obtain h₀|⟨j,hj⟩ := highest_cases χ z
  · exact (hu fun k _ => h₀ k).elim
  have he : i < j := lt_of_not_ge fun h => hu fun k hk => hj.2 k (h.trans_lt hk)
  exact Or.inr ⟨j,he,hj,(h.mixture_at _ _ hj he).trans (h.mixture_at _ _ hj (Nat.zero_le _)).symm⟩

end Hilbert16.Flags.Layout

open Function Filter Set Topology Complex
namespace Hilbert16.Flags.Layout.TargetFamily
open Transfer
variable {α β Y : Type} {l : Filter α} {m e : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} (P : L.TargetFamily m B (Y:=Y)) (i : Fin (n+1)) (x : β)

variable {P i x} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [l.NeBot] {bg : Fin (n+1) → Y → ℂ}
  {K : Set Y} (S : P.Attains bg K)
include S

lemma Attains.ray_sorted {j : Fin (n+1)} (hj : i ≤ j) : P.rayValue i ≤ᶠ[m] P.rayValue j := by
  rcases hj.eq_or_lt with rfl|hj
  · exact .of_forall fun _ => le_rfl
  obtain ⟨M,hm⟩ := S.control B
  have ha := P.front_packets ((((P.front.forward_smooth M).rates j).gaps i hj).grows.eventually_ge_atTop 0)
  filter_upwards [ha,hm,P.lower,S.matchAt] with x ha hb hu he
  rw [rayValue,rayValue,← he.1.ray,← he.1.ray]
  exact sub_nonneg.mp (ha _ hb hu)

lemma Attains.thin_depth {j : Fin (n+1)} (hj : i ≤ j) (hw : ∀ᶠ x in m,|(P.place x).im| * P.speed j x ≤ 2)
    {t C : ℝ} (ht : 0 < t) (hC : 0 ≤ C) :
    ∀ᶠ x in m,Real.exp (-t*P.depthCost j x) ≤ Real.exp (-C*P.rayValue i x) := by
  filter_upwards [S.ray_sorted hj,S.depth_pays hw (C/t) 1] with x hx hh
  rw [pow_one,div_mul_eq_mul_div,div_le_iff₀ ht] at hh
  exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hx hC,hh])

end Hilbert16.Flags.Layout.TargetFamily
