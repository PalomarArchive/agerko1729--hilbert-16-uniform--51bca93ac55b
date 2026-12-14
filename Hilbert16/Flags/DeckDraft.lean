module

public import Hilbert16.Flags.DeckSeed

@[expose] public section

/-! The Taylor predictor exactly interpolates its own Gaussian
request. Its dependent backgrounds therefore match holomorphic
test paths through the first real derivative. -/

noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}

namespace Deck
variable {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {A p ε δ : ℝ} {d k : ℕ} {i : Fin (n+1)}
local notation "Ω" => late m B
local notation "P" => D.sample bg B

variable (d : ℕ) (φ : ℂ→ι→ℂ) (z : ℂ)

def ask : Gaussian.Request ι d := ⟨z,predict d φ z,retract (φ z.re),fun k => retract (iteratedDeriv (k.val+1) φ (z.re:ℂ))⟩

lemma ask_exact (ha : AnalyticAt ℂ φ z.re) (hr : ∀ᶠ t:ℝ in 𝓝 z.re,lift (retract (φ t)) = φ t) :
    (ask d φ z).taylor = predict d φ z := by
  funext j
  rw [predict_eq,Gaussian.Request.taylor]
  have h₀ := congrFun hr.self_of_nhds j
  change lift (retract (φ z.re)) j + _ = _
  rw [h₀]
  refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
  rw [traceAxis.jet j ha]
  exact congrArg (fun a => TrialSegment.divided (k.val+1) z.im • (Complex.I^(k.val+1)*a))
    (congrFun (living_jet ha hr _) j)

lemma predict_reflect (ha : AnalyticAt ℂ φ z.re) (hr : ∀ᶠ t:ℝ in 𝓝 z.re,lift (retract (φ t)) = φ t) :
    predict d φ (conj z) = conj ∘ predict d φ z := by
  rw [← ask_exact d φ z ha hr,← ask_exact d φ (conj z) ha hr]
  funext j
  simp only [comp_apply,Gaussian.Request.taylor,ask,conj_re,conj_im,map_add,conj_ofReal,map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
  simp only [TrialSegment.divided,real_smul,map_mul,conj_ofReal,map_pow,conj_I]
  simp only [ofReal_div,ofReal_pow,ofReal_neg]
  rw [neg_pow,neg_pow Complex.I]
  ring

variable {g : β→ℂ→ι→ℂ} (h : SeamJets m B y g)
local notation "Q" => (fun x : β × ℂ => ask d (g (Prod.fst x)) (Prod.snd x))
include h

lemma SeamJets.receding : Gaussian.Request.Receding Q y 0 Ω := by
  have ht : Continuous (retract (ι:=ι)) := by unfold retract;fun_prop
  refine ⟨ht.continuousAt.tendsto.comp h.limit,tendsto_pi_nhds.mpr fun k => ?_,late.height,?_⟩
  · exact ht.continuousAt.tendsto.comp (h.jets (k.val+1) (by omega))
  filter_upwards [h.regular] with x hx
  unfold Gaussian.Request.close
  rw [ask_exact _ _ _ hx.1 hx.2,show (Q x).target = predict d (g x.1) x.2 from rfl,sub_self,norm_zero,zero_mul]

variable {d}
theorem SeamJets.draft (hd : 0 < d) (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
    (he : D.seed = fun x => predict d (g x)) : D.Draft bg B y d := by
  refine ⟨by rw [he];exact h.recede d 3,?_,by rw [he];exact h.regular.mono fun _ u => predict_reflect _ _ _ u.1 u.2,?_⟩
  · refine ⟨Q,0,h.receding d,hd,.of_forall fun _ => rfl,.of_forall fun x => (congrFun (congrFun he x.1) x.2).symm,?_⟩
    have ha : ∀ᶠ x in Ω,∀ j,L.dep j → AnalyticAt ℂ (bg j) (g x.1 x.2.re) := by
      exact ArcCenters.near_background hg h.limit
    filter_upwards [h.regular,ha] with x hx ha
    have h₀ : lift (Q x).center = g x.1 x.2.re := hx.2.self_of_nhds
    have h₁ : lift ((Q x).jets 0) = deriv (g x.1) (x.2.re:ℂ) := by
      change lift (retract (iteratedDeriv 1 _ _)) = _
      rw [living_jet hx.1 hx.2,iteratedDeriv_one]
    have he' (j) : (fun t:ℝ => (P).background x j t) = (bg j ∘ g x.1) ∘ ofReal := by
      funext t
      change bg j (D.seed x.1 t) = bg j (g x.1 t)
      simp only [he,predict_axis]
    rw [h₀,h₁]
    refine ⟨fun _ _ => rfl,fun j _ => (congrFun (he' j) x.2.re).symm,fun j hj => ?_⟩
    rw [he']
    exact ((ha j hj).differentiableAt.hasFDerivAt.comp_hasDerivAt _ hx.1.differentiableAt.hasDerivAt).comp_ofReal
  rw [he]
  exact fun j => ⟨3,h.defect d j⟩

end Deck
end Hilbert16.Flags.Layout




