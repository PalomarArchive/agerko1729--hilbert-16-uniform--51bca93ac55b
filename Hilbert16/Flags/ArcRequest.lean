module

public import Hilbert16.Flags.PivotTargets
public import Hilbert16.Flags.ArcContact

@[expose] public section

/-! Build auxiliary test families with the prescribed
ordinary arc as their complete background. -/

noncomputable section
open Function Filter Set Topology
open scoped ComplexConjugate
namespace Hilbert16.Flags.Gaussian.Request
open Complexify
variable {ι : Type} [Fintype ι] {d : ℕ} (Q : Request ι d) (y : ι → ℝ)

lemma complexJet (k : ℕ) : iteratedDeriv k (Q.path y 1 0) = Q.path y 1 k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ,ih]
    exact funext fun z => (Q.deriv y 1 k z).deriv

omit [Fintype ι] in
lemma real_taylor (hz : Q.place.im = 0) : Q.taylor = lift Q.center := by
  funext i
  simp [taylor,TrialSegment.divided,hz,Complexify.lift]

end Hilbert16.Flags.Gaussian.Request

namespace Hilbert16.Flags.Layout
open Complexify Transfer DiscEstimate
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  (L : Layout f l n) {B C : ℝ} {a : β → α}
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (y : ι → ℝ) (Q : β → Gaussian.Request ι d)
  (ha : Tendsto a m l) (hb : ∀ᶠ x in m,-B ≤ (Q x).place.re)

def requestFamily : L.TargetFamily m B (Y := ι → ℂ) :=
  ⟨a,fun x => (Q x).place,.inl ha,hb,fun x i => bg i ∘ (Q x).path y 1 0,fun x => (Q x).target⟩

variable {L bg y Q}
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  (ht : Gaussian.Request.Receding Q y C m) (hd : 0 < d)
include hg ht hd

theorem request_jets : (L.requestFamily bg y Q ha hb).TargetJets bg Q := by
  have hp := (analytic_lift y).continuousAt.tendsto.comp ht.value
  have hA : ∀ᶠ x in m,∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift (Q x).center) := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : L.dep i
    · exact (hp.eventually (hg _ hi).eventually_analyticAt).mono fun _ h _ => h
    exact .of_forall fun _ hj => (hi hj).elim
  refine ⟨hd,.of_forall fun _ => rfl,.of_forall fun _ => rfl,?_⟩
  filter_upwards [ht.accurate,hA] with x hx hA
  refine ⟨fun i _ => congrArg (bg i) ((Q x).hits y 1 one_ne_zero hx).symm,
    fun i _ => congrArg (bg i) ((Q x).first y 1).symm,fun i hi => ?_⟩
  have he := (hA _ hi).differentiableAt.hasFDerivAt
  rw [← (Q x).first y 1] at he
  have ht := (he.comp_hasDerivAt _ ((Q x).speed y 1 one_ne_zero hd)).comp_ofReal
  rw [(Q x).first] at ht
  exact ht

variable [l.NeBot] (hr : ∀ᶠ x in m,(Q x).place.im = 0)
include ha hb hs hr

lemma request_core : ∀ᶠ x in m,(Q x).place ∈
    L.targetCore (a x) ((L.requestFamily bg y Q ha hb).background x) B (Fin.last n) 1 :=
  (request_jets ha hb hg ht hd).narrow ht hg hs (hr.mono fun _ h => by simp [requestFamily,h])

theorem request_interior :
    Tendsto (fun x => L.jointPoint bg (a x) ((Q x).place,(Q x).target)) m (L.interiorFilter bg (lift y)) := by
  rcases m.eq_or_neBot with hm|hm
  · simp [hm]
  have hp := request_jets ha hb hg ht hd
  exact (hp.interior ht hg hs (request_core ha hb hg hs ht hd hr)).congr' (hp.reach.mono fun _ h => h.point)

theorem request_tiny {F : Point n (ι → ℂ) → ℂ} {v : ι → ℂ} {c : ℂ}
    {W₀ : Filter (Point n (ι → ℂ))} (hp : L.PivotProfile y bg v F c W₀) (k : ℕ) :
    Tendsto (fun x => iteratedDeriv k (L.onPath bg F (a x) ((Q x).path y 1 0)) ((Q x).place.re:ℂ)) m (𝓝 0) := by
  obtain ⟨g,hh,hg',hj⟩ := hp.value
  have ht' (ε : ℝ) (he : 0 < ε) := (request_jets ha hb hg ht hd).tiny ht hg hs
    (request_core ha hb hg hs ht hd hr) hj hh hg' k he
  let s := fun x => iteratedDeriv k (L.onPath bg F (a x) ((Q x).path y 1 0)) ((Q x).place.re:ℂ)
  have he : Tendsto (fun x => s x/(k.factorial:ℂ)) m (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [ht' _ (half_pos he)] with x hx
    rw [dist_zero_right]
    exact (hx.coeff k le_rfl).trans_lt (half_lt_self he)
  have hf : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  simpa only [zero_mul,div_mul_cancel₀ _ hf] using he.mul_const (k.factorial:ℂ)

end Hilbert16.Flags.Layout
