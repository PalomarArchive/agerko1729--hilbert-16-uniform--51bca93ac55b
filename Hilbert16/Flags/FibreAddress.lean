module

public import Hilbert16.Flags.SeamCarrier

@[expose] public section

/-! At a fixed anchor a varying family of predictors can be
tested by a single batch of receding requests. -/

noncomputable section
open Function Set Filter Topology Complex Asymptotics
namespace Hilbert16.Flags.Layout.Deck
open Complexify Transfer
variable {α β γ ι Y : Type} [Fintype ι] {l : Filter α} {m : Filter β} {e : Filter γ}
  {f : Frame α} {n : ℕ} {L : Layout f l n} {A B U p : ℝ} {drift : Option ℝ}
  {y y' : ι→ℝ} {d N : ℕ} {a : α} {φ : γ→ℂ→ι→ℂ}
  {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {g : (β × γ) × ℂ → Point n (ι→ℂ)}
local notation "𝒰" => SProd.sprod e onward

open RealProfile

def Batch (e : Filter γ) (y : ι→ℝ) (φ : γ→ℂ→ι→ℂ) (N : ℕ) :=
  Curves (e ×ˢ onward) (re ∘ Prod.snd) (φ ∘ Prod.fst) y N

lemma Batch.of_seam (h : SeamJets e B y φ) (N : ℕ) : Batch e y φ N := by
  have ht : 𝒰 ≤ late e B := by
    refine le_inf (le_inf (tendsto_comap_iff.mpr tendsto_fst) ?_) ?_
    · exact le_principal_iff.mpr ((onward.real.comp tendsto_snd).eventually_ge_atTop (-B))
    exact map_le_iff_le_comap.mp (onward.height.comp tendsto_snd)
  exact ⟨h.regular.filter_mono ht,h.limit.mono_left ht,fun k hk _ => (h.jets k hk).mono_left ht⟩

lemma Batch.state {g : α→ℂ × (ι→ℂ)→ι→ℂ}
    (h : Batch e y φ N) (hg : State (fixed a) y g y' N) : Batch e y' (RealProfile.state g (fun _ => a) φ) N :=
  hg.curves (a:=fun _ => a) h (tendsto_map.comp (onward.real.comp tendsto_snd))

def addressFamily (ha : L.FixedAnchor a) (B : ℝ) (bg : Fin (n+1)→(ι→ℂ)→ℂ) (φ : γ→ℂ→ι→ℂ) :
    L.TargetFamily 𝒰 B («Y»:=ι→ℂ) :=
  ⟨fun _ => a,Prod.snd,.inr ⟨a,ha,.rfl,onward.real.comp tendsto_snd⟩,
    (onward.real.comp tendsto_snd).eventually_ge_atTop (-B),fun x j => bg j ∘ φ x.1,Function.uncurry φ⟩

variable (h : Batch e y φ (d+2))
local notation "Q" => (fun x : γ × ℂ => ask d (φ (Prod.fst x)) (Prod.snd x))
include h

lemma Batch.receding : Gaussian.Request.Receding Q y 0 𝒰 := by
  have ht : Continuous (retract (ι:=ι)) := by unfold retract;fun_prop
  refine ⟨ht.continuousAt.tendsto.comp h.limit,tendsto_pi_nhds.mpr fun k => ?_,onward.height.comp tendsto_snd,?_⟩
  · exact ht.continuousAt.tendsto.comp (h.stops (k.val+1) (by omega) k.isLt)
  filter_upwards [h.regular] with x hx
  unfold Gaussian.Request.close
  change ‖(ask d (φ x.1) x.2).target - _‖ ≤ _
  simp only [Function.comp_apply] at hx
  rw [ask_exact _ _ _ hx.1 hx.2,show (Q x).target = predict d (φ x.1) x.2 from rfl,sub_self,norm_zero,zero_mul]

theorem Batch.sampling (ha : L.FixedAnchor a) (B : ℝ) (hd : 0 < d)
    (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y)) :
    (addressFamily (e:=e) ha B bg (fun x => predict d (φ x))).Sampling bg y d := by
  refine ⟨Q,0,h.receding,hd,.of_forall fun _ => rfl,.of_forall fun _ => rfl,?_⟩
  have hh : ∀ᶠ x in 𝒰,∀ j,L.dep j → AnalyticAt ℂ (bg j) (φ x.1 x.2.re) :=
    ArcCenters.near_background hg h.limit
  filter_upwards [h.regular,hh] with x hx hh
  simp only [Function.comp_apply] at hx
  have h₀ : lift (Q x).center = φ x.1 x.2.re := hx.2.self_of_nhds
  have h₁ : lift ((Q x).jets 0) = deriv (φ x.1) (x.2.re:ℂ) := by
    change lift (retract (iteratedDeriv 1 _ _)) = _
    rw [living_jet hx.1 hx.2,iteratedDeriv_one]
  have he (j) : (fun t:ℝ => (addressFamily (e:=e) ha B bg (fun u => predict d (φ u))).background x j t) =
      (bg j ∘ φ x.1) ∘ ofReal := by
    funext t
    exact congrArg _ (predict_axis _ _ _)
  rw [h₀,h₁]
  refine ⟨fun _ _ => rfl,fun j _ => (congrFun (he j) x.2.re).symm,fun j hj => ?_⟩
  rw [he]
  exact ((hh j hj).differentiableAt.hasFDerivAt.comp_hasDerivAt _ hx.1.differentiableAt.hasDerivAt).comp_ofReal

end Hilbert16.Flags.Layout.Deck

