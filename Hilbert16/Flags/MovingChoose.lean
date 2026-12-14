module

public import Hilbert16.Flags.MovingWeights

@[expose] public section

/-! Successive isolation with a separately certified normalizer. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Gluing
variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k d : ℕ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
  {Y : Type} [Zero Y] {R : β → TestPath.Bands Y} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
  (W : Fin (n+1) → β × ℂ → ℂ)


variable {T W} [m.NeBot]

lemma Passable.advance_weight (hb : T.Passable R i k w G) (hW : T.Weights W) (hi : i ≠ 0) (ha : T.Cut W R i w t I)
    {s : ℝ} (hs : s ∈ I) (he : (T.collars i k).IsolatedAt (W i) (raw R w) (child R w) s) :
    ∃ ε ∈ Ioc (0:ℝ) (1/4),
      T.Passable R (prev i) (k+1) (w ++ [s]) (T.patch i ε (weight (W i) s * G) (child R w s)) := by
  obtain ⟨hv,hF⟩ := ha.next hi s hs
  obtain ⟨ε,⟨hε,he⟩,h'⟩ := (((TestPath.small_parameters (by norm_num : (0:ℝ)<1/4)).and (hb.weight_pass he)).and hF.extend).exists
  have hh := prev_lt hi
  refine ⟨ε,hε,?_,hv,h' hε (hb.withWeight hW (TestPath.full hε) s)
    he,T.patch_same hh.le (TestPath.full hε)⟩
  have hl := hb.length
  simp only [List.length_append,List.length_singleton,prev]
  change i.val - 1 < i.val at hh
  omega

lemma Passable.earlier_weight (hb : T.Passable R i k w G) (ha : T.Cut W R i w t I) (h : T.Selections W R) (hW : T.Weights W)
    {s : ℝ} (hs : s ∈ I) (hst : s < t) (he : (T.collars i k).IsolatedAt (W i) (raw R w) (child R w) s) :
    (T.collars i (k+3)).small (child R w s) := by
  by_cases hi : i = 0
  · exact T.small_later (Nat.zero_le _) (Collars.small_congr (T.collars i 0).small_zero (ha.zero hi s hs hst))
  obtain ⟨ε,hε,hG⟩ := hb.advance_weight hW hi ha hs he
  have hf := hG.ray_flat h hW (ha.earlier hi s hs hst)
  have hh := hG.regular.small hi hf
  exact Collars.small_congr hh (T.patch_match le_rfl (TestPath.full hε) _)

/-- At most three stages are consumed per earlier child. The
bound does not depend on its chosen junction. -/
theorem Passable.isolate_weight (hb : T.Passable R i k w G) (ha : T.Cut W R i w t I) (h : T.Selections W R) (hW : T.Weights W) :
    (T.collars i (k+3*I.card)).IsolatedAt (W i) (raw R w) (child R w) t := by
  classical
  let J := fun a : ℝ => I.filter (fun b => b < a)
  let d := fun a => k+3*(J a).card
  have hmono {a b : ℝ} (hb : b ∈ I) (h : b < a) : d b + 3 ≤ d a := by
    have hs : J b ⊆ J a := by
      intro s hs
      obtain ⟨hs,ht⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_filter.mpr ⟨hs,ht.trans h⟩
    have h₁ : b ∈ J a := Finset.mem_filter.mpr ⟨hb,h⟩
    have h₂ : b ∉ J b := by simp [J]
    have hc := Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hs,fun e => h₂ (e.symm ▸ h₁)⟩)
    unfold d
    omega
  have h₀ : d t ≤ k+3*I.card := by
    unfold d
    gcongr
    exact Finset.filter_subset _ _
  refine picked_later h₀ ?_
  let S := (I : Set ℝ) ∩ Iic t
  have hw : S.WellFoundedOn (· < ·) := (I.finite_toSet.subset inter_subset_left).wellFoundedOn
  refine hw.induction (P := fun a => (T.collars i (d a)).IsolatedAt (W i) (raw R w) (child R w) a) ⟨ha.mem,le_refl t⟩ ?_
  intro a ha' ih
  refine ha.pick (d a) a ha'.1 ha'.2 fun b hb' hba => ?_
  have ht := hba.trans_le ha'.2
  exact T.small_later (hmono hb' hba)
    ((hb.later (show k ≤ d b by unfold d; omega)).earlier_weight ha h hW hb' ht (ih b ⟨hb',ht.le⟩ hba))

lemma Passable.follow_weight (hb : T.Passable R i k w G) (hi : i ≠ 0) (ha : T.Cut W R i w t I)
    (h : T.Selections W R) (hW : T.Weights W) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), T.Passable R (prev i) (k+3*I.card+1) (w ++ [t])
      (T.patch i ε (weight (W i) t * G) (child R w t)) := by
  have hh := hb.later (show k ≤ k+3*I.card by omega)
  obtain ⟨hv,hF⟩ := ha.next hi t ha.mem
  filter_upwards [TestPath.small_parameters (by norm_num : (0:ℝ)<1/4),hh.weight_pass (hb.isolate_weight ha h hW),hF.extend] with ε hε he hf
  have hu := prev_lt hi
  refine ⟨?_,hv,hf hε (hh.withWeight hW (TestPath.full hε) t) he,T.patch_same hu.le (TestPath.full hε)⟩
  have hl := hb.length
  simp only [List.length_append,List.length_singleton,prev]
  change i.val - 1 < i.val at hu
  omega



end Hilbert16.Flags.Layout.Moving
