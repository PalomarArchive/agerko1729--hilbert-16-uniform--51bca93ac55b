module

public import Hilbert16.Flags.Variations.TraceInput
public import Hilbert16.Flags.Intrinsic.MirrorSeries

@[expose] public section

/-! The independent pilot reflects throughout its disc
by the identity principle. -/

noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.Layout.Deck
open Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ}
  {B B' A M p δ : ℝ} {y : ι→ℝ} {i : Fin (n+1)}
local notation "Ω" => late m B
local notation "b" => background bg D.seed

variable {φ ψ : β → ℂ → ι → ℂ} {P : Profile n ι} {k : ℕ} {a : β → α} {ha : Tendsto a m l}
local notation "Y" => (ι→ℂ)
open Profile Response Metric
local notation "R" => restored P L bg a ha d k φ ψ
local notation "ρ" => fun x => predictFrom k (φ x) (ψ x)
local notation "e" => active (R) bg B i A p δ

open scoped ComplexConjugate

lemma reflect_disc {g : ℂ → Y} {z : ℂ} {r : ℝ} (hz : z ∈ closedBall (z.re:ℂ) r)
    (hg : AnalyticOnNhd ℂ g (closedBall (z.re:ℂ) r))
    (hs : ∀ᶠ u:ℝ in 𝓝 z.re,lift (retract (g u)) = g u) : g (conj z) = star (g z) := by
  let W := closedBall (z.re:ℂ) r
  have ht : Tendsto ofReal (𝓝[≠] z.re) (𝓝[≠] (z.re:ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      Filter.Eventually.mono self_mem_nhdsWithin fun _ h => ofReal_injective.ne h⟩
  have hm {w} (hw : w ∈ W) : star w ∈ W := by
    change dist (conj w) (z.re:ℂ) ≤ r
    rw [dist_eq_norm,← conj_ofReal z.re,← map_sub,norm_conj,← dist_eq_norm];exact hw
  funext j
  let F := fun z => g z j
  have ha : AnalyticOnNhd ℂ F W := fun _ h => ((ContinuousLinearMap.proj j : Y →L[ℂ] ℂ).analyticAt _).comp (hg _ h)
  have hb : AnalyticOnNhd ℂ (star ∘ F ∘ star) W := fun _ h => Complexify.analytic_star (ha _ (hm h))
  have he : ∀ᶠ t:ℝ in 𝓝 z.re,F t = (star ∘ F ∘ star) t := by
    filter_upwards [hs] with t he
    change g t j = conj (g (conj (t:ℂ)) j)
    rw [conj_ofReal,← he]
    exact (conj_ofReal _).symm
  have hu := ha.eqOn_of_preconnected_of_frequently_eq hb (convex_closedBall _ _).isPreconnected
    (mem_closedBall_self (dist_nonneg.trans hz))
    (ht.frequently ((he.filter_mono nhdsWithin_le_nhds).frequently)) hz
  change g z j = conj (g (conj z) j) at hu
  change g (conj z) j = conj (g z j)
  rw [hu,conj_conj]

theorem PilotTrace.reflect (h : PilotTrace P m B φ ψ) (hf : SeamJets m B y φ) (k : ℕ) :
    ∀ᶠ x in Ω,predictFrom k (φ x.1) (ψ x.1) (conj x.2) = star (predictFrom k (φ x.1) (ψ x.1) x.2) := by
  obtain ⟨r,hr,K,_,hK⟩ := h.disc
  have ht := (late.height (m:=m) (B:=B)).abs
  rw [abs_zero] at ht
  filter_upwards [hK,hf.regular,h.real,ht.eventually_le_const hr.1] with x hK hf hh hx
  have hz : x.2 ∈ closedBall (x.2.re:ℂ) r := by
    rw [mem_closedBall,dist_eq_norm,show x.2-(x.2.re:ℂ)=(x.2.im:ℂ)*I by rw [sub_eq_iff_eq_add,add_comm,re_add_im],
      norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs]
    exact hx
  have hu := reflect_disc hz (fun z hz => (hK z hz).1) hh
  have ha := (hK _ (mem_closedBall_self hr.1.le)).1
  rw [predictFrom,predictFrom,hu,predict_reflect k _ _ hf.1 hf.2,predict_reflect k _ _ ha hh,star_add,star_sub];rfl

end Hilbert16.Flags.Layout.Deck

