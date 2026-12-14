module

public import Hilbert16.Flags.Variations.Costs
public import Hilbert16.Flags.EchoPrices

@[expose] public section

/-! On an adjacent turning collar the compensated weights
dominate the upper real scale even at the lower input. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Spectrum TrialSegment Implicit Layout Transfer Asymptotics
variable {α κ Y : Type} {m : Filter α} {l : Filter κ} {f : Frame α} {n : ℕ}
  {L : Layout f m n} {i j : Fin (n+1)} {x z : κ → Point n Y} {t : κ → ℂ}
  {H : Site L i x t l} {U V W : κ → ℝ}

lemma Masks.Surplus.down {M : Masks l} (hg : M.Surplus U)
    (hv : Tendsto V l atTop) (h : CostsAtMost l V U) : M.Surplus V := by
  obtain ⟨b,_,hb⟩ := h
  intro c
  filter_upwards [hg (|c| * b),hb,hv.eventually_ge_atTop 0] with a ha hh hv d hd
  refine ((mul_le_mul_of_nonneg_right (le_abs_self _) hv).trans ?_).trans (ha d hd)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (abs_nonneg _)

theorem Site.parent_surplus (H : Site L i x t l) (hu : Tendsto U l atTop)
    (hx : CostsAtMost l U (height i ∘ x)) : H.masks.Surplus U := by
  obtain ⟨b,hb,hh⟩ := hx
  apply H.masks.surplus.down hu
  refine ⟨b,hb,hh.mono fun a ha => ha.trans (mul_le_mul_of_nonneg_left ?_ hb.le)⟩
  change ((x a).1 i).re ≤ 1 + ((x a).1 i).re + costHeight i (t a)
  linarith [costHeight_nonneg i (t a)]

theorem Overlap.child_surplus (h : Overlap L j z l) (H : Site L i x t l)
    (hi : i.val+1 = j.val) (hc : ∀ᶠ a in l,L.WeightCover i (x a) (z a)) :
    H.masks.Surplus (height j ∘ z) := by
  intro C
  have ht : ∀ᶠ a in l,∀ k s,allowed L i k s → (8*C)*height j (z a) ≤ compensated k s (z a) := by
    refine eventually_all.mpr fun k => eventually_all.mpr fun s => ?_
    by_cases hk : allowed L i k s
    · obtain ⟨hd,hg,hl,hs⟩ := hk
      exact (h.cost k s hd (by omega) (by omega) (fun u hu => lt_of_le_of_lt (hs u hu) (by omega))
        (8*C)).mono fun _ h _ => h
    exact .of_forall fun _ h => (hk h).elim
  filter_upwards [ht,hc] with a ha hb d hd
  obtain ⟨k,s,hs,rfl⟩ := (weight_iff L i d (x a)).mp hd
  have hr := (ha k s hs).trans (hb k s hs.1 hs.2.2.1 hs.2.2.2)
  change C*height j (z a) ≤ _
  linarith

theorem Overlap.child_cost (h : Overlap L j z l) (H : Site L i x t l)
    (hi : i < j) (ht : Rate l (height j ∘ z) 0 (fun a => |(t a).im|⁻¹))
    (hx : CostsAtMost l (height i ∘ x) (height i ∘ z)) :
    CostsLess l H.masks.V (height j ∘ z) :=
  H.child_cost (h.large j le_rfl) ht ((CostsLess.of_little (h.large j le_rfl) (h.lower i hi)).down hx)

end Hilbert16.Flags.Response



