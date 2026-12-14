module

public import Hilbert16.Flags.Variations.SideGrowth
public import Hilbert16.Flags.Variations.Linked

@[expose] public section

/-! Transitions at buffered flanks satisfy the same uniform
angular estimates as the fully receding side. -/

noncomputable section
open Filter Function Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response TrialSegment Spectrum Implicit
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {side : Bool} {y : ι→ℝ}
local notation "Y" => (ι→ℂ)
local notation "X" => Point n (ι→ℂ)
local notation "ℬ" => L.sampleBorder y bg i side
variable {M A B C p : ℝ} {d : ℕ}
  {P : L.TargetFamily m B («Y»:=ι→ℂ)} {Q : β → Gaussian.Request ι d}
  [l.NeBot] (hc : L.FreezeContext M y bg)
attribute [local irreducible] sampleBorder
variable {u v : β → Point n (ι→ℂ)} {a : ℝ}
local notation "𝓦" => (height i ∘ u)

include hc
omit [l.NeBot] in
theorem ExponentialGap.paired (h : L.ExponentialGap bg i u v m) (hs : SideGrowth y i u m)
    (hb : ∀ᶠ x in m,L.Balanced bg (u x)) : L.Paired bg i u v m := by
  obtain ⟨he,a,ha,hh⟩ := h.rate hs.large
  exact paired_of_growth hc hs.large hs.cost hs.off hs.center hs.scales hb ha hh he

variable {U : ℝ} {w : Option ℝ} {T : L.Moving m A B U p w} {Z : ℕ → β × ℂ → Point n (ι→ℂ)}

theorem Moving.Linked.paired (h : T.Linked bg Z) (hA : M ≤ A) (hU : 2 ≤ U)
    (hj : T.MasterTrial y bg i (Z (i.val+1))) (hi : i ≠ 0) :
    L.Paired bg i (Z (i.val+1)) (Z i.val) (T.flank i 0) := by
  obtain ⟨P,_,_,_,_,hQ,hr,_,he,hx⟩ := hj.reaches_fence hc hU hA
  have hb : ∀ᶠ x in T.flank i 0,L.Balanced bg (Z (i.val+1) x) := by
    filter_upwards [hQ.reach.filter_mono (T.flank_le i 0),hx] with x hq hx
    rw [← hx,hq.point];exact L.joint_balanced _ _ _
  have hs := (hQ.fence_growth hc hr hA (hU.trans (lt_add_one U).le) he).congr hx
  exact (h i hi).paired hc hs hb

omit hc
namespace Deck
variable {D : L.Deck m ι} {k : ℕ} (H : D.Data bg y M A B p d k) {s : Filter (β × ℂ)}
    (base : β × ℂ → Point n (ι→ℂ)) (hi : i ≠ 0) (hs : ∀ η>0,s ≤ D.overlap bg B i A p η)
include H hi hs

theorem Data.side_growth : SideGrowth y i (D.raw bg i) s := by
  obtain ⟨ε,hε,he,hx⟩ := ((TestPath.small_parameters one_pos).and
    ((H.rows.echo_sample (i:=i) H.analytic H.draft).and (H.rows.echo_same (i:=i)))).exists
  have h₀ : s ≤ D.active bg B i A p ε := (hs ε hε.1).trans inf_le_left
  have h₁ : Tendsto id (D.active bg B i A p ε) (late m B) := tendsto_id.mono_left TargetFamily.part_le
  let Z := (D.echo bg B i).reindex h₁
  obtain ⟨S⟩ := (H.draft.sampling.reindex h₁).attains H.analytic H.symmetry
  have hz : Z.point =ᶠ[s] D.raw bg i := (hx.mono fun _ h => h.2).filter_mono h₀
  have hs' : ∀ η>0,s ≤ Z.overlap A (p+1) i η := by
    intro η hη
    have hh (j : Fin (n+1)) (hj : s ≤ D.active bg B j A p (η/2)) :
        s ≤ Z.part A (p+1) j η := by
      have h₂ : Tendsto id s (D.active bg B i A p ε) := tendsto_id.mono_left h₀
      refine le_inf h₀ (le_principal_iff.mpr ?_)
      exact (he.2.reindex h₂).active (S.reindex h₂) (H.fixed.pos.le.trans H.ample) H.low
        (lt_add_one p) (by linarith [H.room] : p ≤ (d:ℝ)) (half_pos hη).le (half_lt_self hη)
        (le_principal_iff.mp (hj.trans inf_le_right))
    exact le_inf (hh i ((hs _ (half_pos hη)).trans inf_le_left)) (hh (prev i) ((hs _ (half_pos hη)).trans inf_le_right))
  obtain ⟨Q,C,hr,hQ⟩ := he.1
  exact (hQ.adjacent_growth H.context hr H.ample (H.low.trans (lt_add_one p).le) hi hs').congr hz

theorem Data.paired : L.Paired bg i (D.raw bg i) (D.previous bg base i) s :=
  (H.gap_pair base hi hs).paired H.context (H.side_growth hi hs) (.of_forall fun _ => L.joint_balanced _ _ _)

end Deck
end Hilbert16.Flags.Layout
