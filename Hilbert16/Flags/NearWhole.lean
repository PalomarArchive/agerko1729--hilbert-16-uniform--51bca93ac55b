module

public import Hilbert16.Flags.Trim

@[expose] public section

/-! Whole-band recovery with degree-dependent collar widths. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Transfer
variable {α : Type*} {β : Type} {l : Filter α} {m : Filter β} [m.NeBot] {f : Frame α} {n q : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p drift}
  {Y : Type} {ord : β × ℂ → Y} {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)}
  {w : List ℝ} {hq : q+1 ≤ n+1} {V : Point n Y → ℂ} {H : ℝ → Tree n Y q} {S : Support}
  {G : β × ℂ → ℂ} {k d : ℕ} {t : ℝ}

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  (hm : T.Match ord R w (.step V S H)) (hl : Tree.Legal J (.step V S H))
  (hf : T.NearFits ord (.step V S H) hq) (hk : K ⊆ J) (ho : T.OnBand ord K 0)
  (hg : T.Passable R (top hq) k w G) (h : T.Expands R)
  (hv : Tree.Cleared J (.step V S H) 0)
include hm hl hf hk ho hg h hv

lemma Match.negative_near [Driven drift] (hs : t ∈ S.cut 0) (ht : t < 0) (r : ℝ) :
    Expansion.Estimate (T.flank (top hq) (k+3*(Tree.budget S 0).card+3)) (T.re (top hq))
      (weight (T.Z (top hq)) (-t) * T.eval ord (H t).root) r := by
  have he : ∀ t < 0, (H t).Null J := fun _ ht => hv.below ht
  have hb := hm.near_budget hl hf hk ho he
  by_cases hi : top hq = 0
  · have heq : q = 0 := congrArg Fin.val hi
    subst q
    refine ⟨0,?_⟩
    have ht' := he t ht []
    have hq' := (T.flank_le 0 (k+3*(Tree.budget S 0).card+3)).trans (T.later (Nat.zero_le _))
    filter_upwards [ho.mem.filter_mono hq'] with x hx
    have hz : T.eval ord (H t).root x = 0 := by
      cases he : H t with
      | pair F => rw [he] at ht'; exact ht' _ (hk hx) (Tree.sign (T.point ord x))
    simp [hz,Real.exp_nonneg]
  rw [← hm.child]
  have ht' : t ∈ Tree.budget S 0 :=
    Finset.mem_insert_of_mem (Support.mem_cut.mpr ⟨(Support.mem_cut.mp hs).1,ht.le.trans (le_add_of_nonneg_right zero_le_one)⟩)
  exact hg.flank_arbitrary hb h hi ht' ht r

omit hv in
lemma Match.center_near [Driven drift] (hv : Tree.First J (.step V S H) 0 0 d) :
    Tendsto (T.eval ord (H 0).root) (T.flank (top hq) (k+d)) (𝓝 0) := by
  by_cases hi : top hq = 0
  · have heq : q = 0 := congrArg Fin.val hi
    subst q
    have he := hv.at_order
    rw [Exponent.toList_succ,Tree.array_next] at he
    change (H 0).array [] = 0 at he
    obtain ⟨d',hh⟩ := hv.cleared.next.first
    change Tree.First J (H 0) 0 ((H 0).array []) d' at hh
    rw [he] at hh
    have hb := hh.terminal.1
    refine tendsto_const_nhds.congr' ?_
    have hq' := (T.flank_le 0 (k+d)).trans (T.later (Nat.zero_le _))
    exact (ho.mem.filter_mono hq').mono fun x hx => (hb (T.point ord x) (hk hx)).symm
  have ha : ∀ σ, T.Lateral ((0 : Y → ℂ) ∘ ord) σ 0 :=
    fun _ => Eventually.of_forall fun _ => tendsto_const_nhds
  have he := hm.near_leaf (μ := 0) hl hf hk ho ha hv (fun _ => rfl)
  have ht := he.flank_child hg h hi
  simpa only [factors_null,Pi.zero_apply,one_mul,hm.child] using ht

end Hilbert16.Flags.Layout.Moving


namespace Hilbert16.Flags.Layout.Moving
open Expansion Transfer
variable {α : Type*} {β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {Y : Type} (ord : β × ℂ → Y) (D : Tree n Y (q+1)) (hq : q+1 ≤ n+1)

variable {T ord D hq} [m.NeBot] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)}
  {w : List ℝ} {G : β × ℂ → ℂ} {k d : ℕ}

theorem Match.near_whole [Driven drift] (hm : T.Match ord R w D) (hl : D.Legal J) (hf : T.NearFits ord D hq)
    (hk : K ⊆ J) (ho : T.OnBand ord K 0) (hg : T.Passable R (top hq) k w G) (h : T.Expands R)
    (hv : Tree.First J D 0 0 d) (hs : T.SideLimit ord D hq)
    (he : G =ᶠ[T.flank (top hq) k] T.eval ord D.root) :
    Tendsto G (T.points (k+d+3*(Tree.budget D.support 0).card+3) (T.zone (top hq))) (𝓝 0) := by
  cases D with
  | step V S H =>
    let i := top hq
    let a := k+d+3*(Tree.budget S 0).card+3
    have h₁ : k+d ≤ a := by unfold a; omega
    have h₂ : k+3*(Tree.budget S 0).card+3 ≤ a := by unfold a; omega
    have hrow : ∀ s ∈ S.cut 0,
        Tendsto (weight (T.Z i) (-s) * T.eval ord (H s).root) (T.flank i a) (𝓝 0) := by
      intro s hs
      rcases (Support.mem_cut.mp hs).2.eq_or_lt with rfl|ht
      · have hz : weight (T.Z i) (-0) = 1 := by funext x; simp [weight]
        rw [hz,one_mul]
        exact (hm.center_near hl hf hk ho hg h hv).mono_left (T.flank_later _ h₁)
      have hu := hm.negative_near hl hf hk ho hg h hv.cleared hs ht 1
      have hd : Decays _ _ _ := ⟨1,one_pos,hu⟩
      exact (hd.tendsto ((T.re_large i _).mono_left (T.flank_le _ _))).mono_left (T.flank_later _ h₂)
    have ht : Tendsto (T.partialSum ord i (S.cut 0) H) (T.flank i a) (𝓝 0) := by
      have he := tendsto_finsetSum (S.cut 0) hrow
      rw [Finset.sum_const_zero] at he
      exact he.congr' (.of_forall fun x => (Finset.sum_apply ..).symm)
    have hside : Tendsto G (T.flank i a) (𝓝 0) := by
      have hu := (hs.mono_left (T.flank_later _ (Nat.zero_le a))).add ht
      rw [zero_add] at hu
      refine hu.congr' ?_
      filter_upwards [he.filter_mono (T.flank_later i (show k ≤ a by omega))] with x hx
      exact (sub_add_cancel _ _).trans hx.symm
    have ha : ∀ σ, T.Lateral ((0 : Y → ℂ) ∘ ord) σ 0 :=
      fun _ => Eventually.of_forall fun _ => tendsto_const_nhds
    have hh := hm.near_leaf (μ := 0) hl hf hk ho ha hv (fun _ => rfl)
    refine tendsto_def.mpr fun s hs => T.flank_join (hside.eventually hs) fun δ hd => ?_
    have hu := hh.fixed_margin h hg hd
    rw [factors_null,one_mul] at hu
    exact (hu.mono_left (T.later h₁)).eventually hs

end Hilbert16.Flags.Layout.Moving
