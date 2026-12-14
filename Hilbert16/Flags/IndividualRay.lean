module

public import Hilbert16.Flags.DeckDraft
public import Hilbert16.Flags.IndividualZone

@[expose] public section

/-! Receding Gaussian samples on an individual ray only
require finitely many real Taylor coefficients. -/

noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}

namespace Deck
variable {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {A p ε δ : ℝ} {d k : ℕ} {i : Fin (n+1)}


def onward : Filter ℂ := comap re atTop ⊓ comap im (𝓝 0)
lemma onward.real : Tendsto re onward atTop := tendsto_comap.mono_left inf_le_left
lemma onward.height : Tendsto im onward (𝓝 0) := tendsto_comap.mono_left inf_le_right

def address {a : α} (ha : L.FixedAnchor a) (B : ℝ) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (g : ℂ→ι→ℂ) :
    L.TargetFamily onward B (Y:=ι→ℂ) :=
  ⟨fun _ => a,id,.inr ⟨a,ha,.rfl,onward.real⟩,onward.real.eventually_ge_atTop (-B),fun _ j => bg j ∘ g,g⟩

lemma onward.arrives {a : α} {b : Fin (n+1) → ℂ → ℂ} {U : ℝ} {drift : Option ℝ}
    (S : L.TestPath a b A B U p drift) (i : Fin (n+1)) :
    Tendsto Prod.snd (S.moving.points 0 (S.moving.zone i)) onward := by
  let T := S.moving
  let s := T.points 0 (T.zone i)
  have hv : Tendsto (fun x : ℝ × ℂ => x.2.re) s atTop := by
    refine tendsto_atTop_mono' _ ?_ (T.anchor 0 (T.zone i))
    filter_upwards [T.here 0 (T.zone i)] with x hx
    exact ((le_max_right _ _).trans (T.stage_start _ _)).trans hx.2
  have hu : Tendsto (fun x : ℝ × ℂ => L.rate a b 0 x.2.re) s atTop :=
    (PointRate.rate_grows (S.rates 0)).comp hv
  refine le_inf (tendsto_comap_iff.mpr hv) (tendsto_comap_iff.mpr ?_)
  refine squeeze_zero_norm' ?_ (hu.const_div_atTop 2)
  filter_upwards [(T.here 0 (T.zone 0)).filter_mono (T.zone_le (Fin.zero_le i) 0),hu.eventually_gt_atTop 0] with x hx hu
  exact (le_div_iff₀ hu).mpr (S.zone_sector 0 hx.1).2.1

structure RayJets (y : ι→ℝ) (g : ℂ→ι→ℂ) (N : ℕ) : Prop where
  regular : ∀ᶠ u:ℝ in atTop,AnalyticAt ℂ g (u:ℂ) ∧ ∀ᶠ t:ℝ in 𝓝 u,lift (retract (g t)) = g t
  limit : Tendsto (fun u:ℝ => g u) atTop (𝓝 (lift y))
  jets : ∀ k:ℕ,0 < k → k ≤ N → Tendsto (fun u:ℝ => iteratedDeriv k g (u:ℂ)) atTop (𝓝 0)

variable {g : ℂ→ι→ℂ} (h : RayJets y g (d+2))
local notation "Q" => ask d g

include h
lemma RayJets.receding : Gaussian.Request.Receding Q y 0 onward := by
  have ht : Continuous (retract (ι:=ι)) := by unfold retract;fun_prop
  refine ⟨ht.continuousAt.tendsto.comp (h.limit.comp onward.real),tendsto_pi_nhds.mpr fun k => ?_,onward.height,?_⟩
  · exact ht.continuousAt.tendsto.comp ((h.jets (k.val+1) (by omega) k.isLt).comp onward.real)
  filter_upwards [onward.real.eventually h.regular] with x hx
  unfold Gaussian.Request.close
  rw [ask_exact _ _ _ hx.1 hx.2,show (Q x).target = predict d g x from rfl,sub_self,norm_zero,zero_mul]

theorem RayJets.sampling {a : α} (ha : L.FixedAnchor a) (B : ℝ) (hd : 0 < d)
    (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y)) :
    (address ha B bg (predict d g)).Sampling bg y d := by
  refine ⟨Q,0,h.receding,hd,.of_forall fun _ => rfl,.of_forall fun _ => rfl,?_⟩
  have hh : ∀ᶠ x in onward,∀ j,L.dep j → AnalyticAt ℂ (bg j) (g x.re) :=
    ArcCenters.near_background hg (h.limit.comp onward.real)
  filter_upwards [onward.real.eventually h.regular,hh] with x hx hh
  have h₀ : lift (Q x).center = g x.re := hx.2.self_of_nhds
  have h₁ : lift ((Q x).jets 0) = deriv g (x.re:ℂ) := by
    change lift (retract (iteratedDeriv 1 _ _)) = _
    rw [living_jet hx.1 hx.2,iteratedDeriv_one]
  have he (j) : (fun t:ℝ => (address ha B bg (predict d g)).background x j t) = (bg j ∘ g) ∘ ofReal := by
    funext t
    exact congrArg _ (predict_axis _ _ _)
  rw [h₀,h₁]
  refine ⟨fun _ _ => rfl,fun j _ => (congrFun (he j) x.re).symm,fun j hj => ?_⟩
  rw [he]
  exact ((hh j hj).differentiableAt.hasFDerivAt.comp_hasDerivAt _ hx.1.differentiableAt.hasDerivAt).comp_ofReal

end Deck
end Hilbert16.Flags.Layout

