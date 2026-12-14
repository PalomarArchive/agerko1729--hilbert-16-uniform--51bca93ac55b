module

public import Hilbert16.Flags.Variations.BorderDisplacement
public import Hilbert16.Flags.Variations.Overlap
public import Hilbert16.Flags.ResponseBalance

@[expose] public section

/-! At either end of a perturbed inward or outward junction
the differential defects are negligible at the parent scale. -/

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
variable [l.NeBot] (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))

variable {j : Fin (n+1)} {u x : β → Point n (ι→ℂ)} {t : β → ℂ} {H : Site L j x t m}
local notation "𝓦" => height i ∘ u
attribute [local irreducible] sampleBorder


omit [Fintype ι] [l.NeBot] in
lemma nearby_surplus (ho : Response.Overlap L i u m) (hi : j.val+1=i.val)
    (hn : Response.Nearby (b:=i) (x:=u) (m:=m) x) (hh : Coupled L i u m x) (H : Site L j x t m) :
    H.masks.Surplus 𝓦 := by
  intro C
  have ht : ∀ᶠ a in m,∀ k s,allowed L j k s → C*height i (u a) ≤ compensated k s (x a) := by
    refine eventually_all.mpr fun k => eventually_all.mpr fun s => ?_
    by_cases hk : allowed L j k s
    · obtain ⟨hd,hg,hl,hs⟩ := hk
      exact (ho.near_cost hn hh k s hd (by omega) (by omega) (fun v hv => lt_of_le_of_lt (hs v hv) (by omega)) C).mono fun _ h _ => h
    exact .of_forall fun _ h => (hk h).elim
  filter_upwards [ht] with a ha d hd
  obtain ⟨k,s,hs,rfl⟩ := (weight_iff L j d (x a)).mp hd
  exact ha k s hs

include hg hs
theorem border_costs (hu : Tendsto u m ℬ) (hv : Rate m 𝓦 0 (fun a => |(t a).im|⁻¹))
    (hx : Active H bg (lift y)) (hj : j=i ∨ j.val+1=i.val)
    (he : ∀ k ≤ j,∃ C,∀ᶠ a in m,‖coord k (x a)-coord k (u a)‖ ≤ C) :
    H.masks.Surplus 𝓦 ∧ CostsAtMost m H.masks.V 𝓦 ∧ (j < i → CostsLess m H.masks.V 𝓦) := by
  have ho : Response.Overlap L i u m := (sample_overlap hg hs).pull hu
  have ht := ho.large i le_rfl
  obtain ⟨C,hC⟩ := he j le_rfl
  have ht' : ∀ᶠ a in m,|height j (x a)-height j (u a)| ≤ C :=
    hC.mono fun _ h => (abs_re_le_norm _).trans h
  have ha : CostsAtMost m (height j ∘ x) (height j ∘ u) :=
    CostsAtMost.of_close (ho.large j (by omega)) (b:=C)
      (ht'.mono fun a h => by change height j (x a) ≤ height j (u a)+C; linarith [le_of_abs_le h])
  rcases hj with rfl|hj
  · have hh : CostsAtMost m (height j ∘ u) (height j ∘ x) := by
      refine ⟨2,by norm_num,?_⟩
      filter_upwards [ht',ht.eventually_ge_atTop (2*C)] with a h hg
      change height j (u a) ≤ 2*height j (x a)
      change 2*C ≤ height j (u a) at hg
      linarith [neg_le_of_abs_le h]
    exact ⟨H.parent_surplus ht hh,H.parent_cost ht hv ha,fun h => (lt_irrefl _ h).elim⟩
  have hn : Response.Nearby (b:=i) (x:=u) (m:=m) x := fun k hk => he k (by omega)
  have hh : Coupled L i u m x := by
    refine hn.coupled (hu.eventually sample_balanced) hx.exacts ?_
    intro k hk
    have he := (((hg k hk).continuousAt.tendsto.comp (sample_center.comp hu)).sub
      ((hg k hk).continuousAt.tendsto.comp hx.base)).norm
    rw [sub_self,norm_zero] at he
    exact ⟨1,he.eventually_le_const one_pos⟩
  have hb := ho.child_cost H (by omega) hv ha
  exact ⟨nearby_surplus ho hj hn hh H,hb.bound,fun _ => hb⟩

end Hilbert16.Flags.Layout





