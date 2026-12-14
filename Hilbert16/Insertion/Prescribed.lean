module

public import Hilbert16.Insertion.ThickBall
public import Hilbert16.Insertion.WidthLimits

@[expose] public section

/-! Select shifted anchors using prescribed representatives of the
independent coordinates. This retains all earlier width slots. -/

noncomputable section
open Function Filter Set Topology
open scoped Classical
namespace Hilbert16.Insertion
open Elimination Flags
variable {α : Type} {D : System α} {a : ℕ → α}

theorem shifted_representatives (h : D.Total) {q : ℕ → Space D.f}
    (hq : D.Vicinity q atTop) (ha : ∀ᶠ i in atTop, a i ∈ active D.f)
    (he : read D.f ∘ a = q) : ∃ R : Reanchor D q, R.x = a ∘ R.σ := by
  let u := Ultrafilter.of (map a atTop)
  have ht : Flags.Records u D.f.Decided := by
    refine Flags.Records.finite fun x _ => Flags.Records.finite fun y _ => Flags.Records.all fun j => ?_
    by_cases hb : ∀ᶠ t in (u : Filter α), x t ≤ Real.exp^[j] (y t)
    · exact (Flags.Records.eventually hb).mono fun _ h => .inl h
    push Not at hb
    exact (Flags.Records.eventually hb).mono fun _ h => .inr h
  obtain ⟨σ,hm,hd⟩ := ht.extract (Ultrafilter.of_le _)
  have hu : D.Vicinity (read D.f ∘ (a ∘ σ)) atTop := by
    rw [← comp_assoc,he]
    exact hq.comp hm.tendsto_atTop
  exact ⟨⟨h,σ,hm,a ∘ σ,fun _ => congrFun he _,hu.motion (hm.tendsto_atTop.eventually ha),hd⟩,rfl⟩

namespace System.Vicinity
variable {ι : Type} {p : Filter ι} {q : ι → Space D.f} (U : D.Vicinity q p)

theorem goes : Tendsto q p (D.box.drift ×ˢ 𝓝 U.c) :=
  (D.box.translates U.far U.drift).prodMk U.snd

include U in
theorem grows {f : Space D.f → ℝ} (h : f ∈ D.W.forms)
    (hv : Tendsto (f ∘ D.box.atHit) atTop atTop) : Tendsto (f ∘ q) p atTop := by
  obtain ⟨a,L,c,he⟩ := h
  have ht := ((L.continuous.tendsto _).comp D.box.hy).add_const c
  have hg : Tendsto (D.W.charge (-a) ∘ D.box.atHit) atTop atTop := by
    rw [D.W.charge_neg]
    refine (hv.atTop_add ht.neg).congr' (Eventually.of_forall fun i => ?_)
    change f (D.box.atHit i) + -(L (D.box.y i) + c) = _
    rw [he]; exact add_neg_cancel_right _ _
  have ha : 0 < -a := by
    rcases lt_trichotomy a 0 with h|rfl|h
    · exact neg_pos.mpr h
    · obtain ⟨_,hh⟩ := (hg.eventually_gt_atTop 0).exists
      simp at hh
    rw [D.W.charge_neg] at hg
    obtain ⟨i,hi,hj⟩ := ((hg.eventually_gt_atTop 0).and
      (((D.W.charge_grows h _).comp D.box.hits).eventually_gt_atTop 0)).exists
    exact ((neg_pos.mp hi).not_gt hj).elim
  have hs := (D.thickScales.charge_grows ha U.c).comp U.goes
  rw [D.thickScales.charge_neg] at hs
  exact (hs.atTop_add (((L.continuous.tendsto _).comp U.snd).add_const c)).congr'
    (Eventually.of_forall fun i => (he (q i)).symm)

end System.Vicinity
end Hilbert16.Insertion
