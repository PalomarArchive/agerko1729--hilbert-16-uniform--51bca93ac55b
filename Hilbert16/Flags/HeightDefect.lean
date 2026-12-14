module

public import Hilbert16.Transfer.Annular.Costs
public import Hilbert16.Flags.WideCore

@[expose] public section

/-! Damping of the antiholomorphic derivative by every
power of the height during successive continuations. -/

noncomputable section
open Set Function Filter Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion CauchyGreen
variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {drift : Option ℝ} (T : L.Moving m A B U p drift)
  {i : Fin (n+1)} {k d : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε : ℝ}

def ThinDefect (k : ℕ) (O : β → Set ℂ) (G : β × ℂ → ℂ) :=
  ∀ N : ℕ,∀ᶠ x in T.points k O,‖delta G x‖ ≤ |x.2.im|^N

lemma patch_germ {x : β × ℂ} (he : ε ∈ Ioc (0:ℝ) (1/4)) (hu : -B < x.2.re)
    (hz : x.2 ∈ T.core i 1 x.1) :
    sectionAt x.1 (T.patch i ε G F) =ᶠ[𝓝 x.2] sectionAt x.1 G := by
  filter_upwards [(T.D x.1).blend_unit he hu hz] with w hw
  exact T.patch_inner (x := (x.1,w)) hw

variable {T}

lemma ThinDefect.restrict (h : T.ThinDefect k O G) (hs : T.points d P ≤ T.points k O) :
    T.ThinDefect d P G := fun N => (h N).filter_mono hs

variable [m.NeBot]

lemma Costs.thin_defect (hc : T.Costs i k (T.zone i) (delta G)) : T.ThinDefect k (T.annulus i) G := by
  obtain ⟨ε,he,r,hr,h⟩ := hc
  intro N
  filter_upwards [h.filter_mono (T.annulus_zone i k),T.height_cost i k N he hr] with x hx hw
  rcases hx with hz|⟨W,hW,hz⟩
  · rw [hz,norm_zero];positivity
  refine hz.trans ?_
  rw [neg_mul,Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _)]
  exact hw W hW

theorem ThinDefect.patch (h : T.ThinDefect k (T.zone i) G) (he : ε ∈ Ioc (0:ℝ) (1/4))
    (hc : T.Costs (prev i) d (T.zone (prev i)) (delta (T.patch i ε G F))) (hd : k ≤ d) :
    T.ThinDefect d (T.zone (prev i)) (T.patch i ε G F) := by
  intro N
  have hu := h.restrict ((T.core_zone i d ⟨one_pos,le_rfl⟩).trans (T.later hd))
  filter_upwards [T.here _ _,T.points_on (hu N) _,T.points_on (hc.thin_defect N) _] with x hx hg hc
  by_cases hz : x.2 ∈ T.core i 1 x.1
  · have he := T.patch_germ (G := G) (F := F) he ((T.back _ _).trans_le hx.2) hz
    change ‖dbar _ _‖ ≤ _
    rw [Gluing.dbar_congr he]
    exact hg hz
  exact hc ((T.D x.1).rim_annulus i ⟨hx.1,hz⟩)

theorem ThinDefect.damped (h : T.ThinDefect k (T.zone i) G) (hc : T.Costs i k (T.zone i) (delta G))
    (N : ℕ) {K : ℝ} (hk : 0 ≤ K) :
    ∀ᶠ x in T.points k (T.zone i),‖delta G x‖ ≤ Real.exp (-K*T.re i x)*|x.2.im|^N := by
  obtain ⟨ε,he,r,hr,hc⟩ := hc
  filter_upwards [h (N*2),hc,T.cost i k _ he hr (show 0 ≤ 2*K by positivity),
    (T.val_large i k _).eventually_ge_atTop 0] with x hu hc ht hv
  rcases hc with hz|⟨W,hW,hz⟩
  · rw [hz,norm_zero];positivity
  have hl := (ht W hW).2.2.2
  have hp : ‖delta G x‖ ≤ Real.exp (-K*T.re i x)^2 := by
    rw [pow_two,← Real.exp_add]
    refine hz.trans (Real.exp_le_exp.mpr ?_)
    unfold re
    linarith [mul_nonneg hk hv]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,pow_two,← pow_mul]
  exact mul_le_mul hp hu (norm_nonneg _) (sq_nonneg _)

end Hilbert16.Flags.Layout.Moving
