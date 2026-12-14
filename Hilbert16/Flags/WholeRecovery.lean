module

public import Hilbert16.Flags.FlankMatch

@[expose] public section

/-! A single additional zero-order transition near the moving side
suffices for coefficient recovery throughout the entire widened zone. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Transfer
variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {Y : Type} (ord : β × ℂ → Y) (D : Tree n Y (q+1)) (hq : q+1 ≤ n+1)

def sideError (c : ℝ) := T.eval ord D.root - T.partialSum ord (top hq) (D.support.cut c) D.next

def SideLimit := Tendsto (T.sideError ord D hq 0) (T.flank (top hq) 0) (𝓝 0)

variable {T ord D hq} [m.NeBot] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)}
  {w : List ℝ} {G : β × ℂ → ℂ} {k d : ℕ}

theorem Match.whole [Driven drift] (hm : T.Match ord R w D) (hl : D.Legal J) (hf : T.Fits ord D hq)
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
        exact (hm.zero_child hl hf hk ho hg h hv).mono_left (T.flank_later _ h₁)
      have hu := hm.negative_row hl hf hk ho hg h hv.cleared hs ht 1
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
    have hh := hm.leaf_uniform (μ := 0) hl hf hk ho ha hv (fun _ => rfl)
    refine tendsto_def.mpr fun s hs => T.flank_join (hside.eventually hs) fun δ hd => ?_
    have hu := hh.fixed_margin h hg hd
    rw [factors_null,one_mul] at hu
    exact (hu.mono_left (T.later h₁)).eventually hs

end Hilbert16.Flags.Layout.Moving
