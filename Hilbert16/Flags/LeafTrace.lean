module

public import Hilbert16.Flags.OuterExtension

@[expose] public section

/-! A quantitative flank transition extends the tiny Taylor
estimates to the entire widened zone. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p}
  {i : Fin (n+1)} {k d : ℕ} {G : β × ℂ → ℂ} {δ : ℝ}
  [m.NeBot] {μ : Fin (n+1) → ℝ} {c c' : ℂ} {Y : Type} [Zero Y]
  {R : β → TestPath.Bands Y} {w : List ℝ}

def FastTail (T : L.Moving m A B U p) (R : β → TestPath.Bands Y) (i : Fin (n+1)) (k : ℕ)
    (w : List ℝ) (G : β × ℂ → ℂ) :=
  Decays (T.flank i k) (T.re i) (if i=0 then G else G-child R w 0)

variable {ε : ℝ}

lemma Leaf.base_damping (hl : T.Leaf R μ 0 c' 0 w d) (hv : 0 < μ 0)
    (h : T.Expands R) (hg : T.Passable R 0 k w G) (hs : T.FastTail R 0 k w G)
    (N : ℕ) (he : 0 < ε) :
    ∀ᶠ x in T.points (k+d) (T.zone 0),(T.divisionCost 0 x)^N * ‖G x‖ ≤ ε := by
  rw [FastTail,ite_eq_left rfl] at hs
  refine T.flank_join (division_decay (T.flank_le _ _) (decay_flank_later hs (by omega)) N he) (fun δ hδ => ?_)
  have hn := hl.fixed_margin h hg hδ
  rw [T.factors_zero] at hn
  refine division_decay (T.core_zone _ _ hδ) ⟨_,hv,0,?_⟩ N he
  filter_upwards [hn.norm.eventually_le_const (by simp : ‖(0:ℂ)‖<1)] with x hx
  rw [zero_sub,Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _),mul_comm]
  simpa only [Pi.mul_apply,norm_mul,norm_weight,re] using hx

theorem Leaf.whole_trace (hl : T.Leaf R μ 0 c' i w d) (hh : ∀ j,j ≠ 0 → μ j = 0) (hv : 0 < μ 0)
    (h : T.Expands R) (hg : T.Passable R i k w G) (hd : T.ThinDefect k (T.zone i) G)
    (hs : T.FastTail R i k w G) (N : ℕ) (he : 0 < ε) :
    ∀ᶠ x in T.points (k+d+1) (T.zone i),Traced G N ε x := by
  by_cases hi : i=0
  · subst i
    have hn := hl.normalized h hg
    rw [T.factors_zero] at hn
    have hF : T.CenterExtension 0 (k+d) (μ 0) 0 G G :=
      ⟨(hg.later (by omega)).regular,hd.restrict (T.later (by omega)),hn.2,.of_forall fun _ => .rfl⟩
    filter_upwards [hF.exterior hv N he,(hl.base_damping hv h hg hs N (half_pos he)).filter_mono (T.later (Nat.le_succ _))]
      with x hF hu
    exact hF hu (by rw [sub_self,norm_zero];positivity)
  rw [FastTail,ite_eq_right hi] at hs
  refine T.flank_join ?_ fun δ hδ => ?_
  · obtain ⟨F,hF,_,heq⟩ := hl.extend_outer hh h hg hd hi ⟨one_pos,le_rfl⟩
    have hG := decay_flank_height (decay_flank_later hs (show k ≤ k+d+1 by omega)) N (half_pos he)
    filter_upwards [(hF.higher hv hi N he).filter_mono (T.flank_le _ _),
      heq.filter_mono (T.flank_later _ (Nat.le_succ _)),hG] with x hF heq hG
    rw [heq] at hF
    exact hF hG
  obtain ⟨F,hF,heq,_⟩ := hl.extend_outer hh h hg hd hi hδ
  filter_upwards [(hF.higher hv hi N he).filter_mono (T.core_zone _ _ hδ),
    heq.filter_mono (T.later (Nat.le_succ _))] with x hF heq
  exact hF (by rw [heq,sub_self,norm_zero];positivity)

end Hilbert16.Flags.Layout.Moving

