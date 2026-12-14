module

public import Hilbert16.Flags.TrialOverlap
public import Hilbert16.Flags.Zone.Shift

@[expose] public section

/-! A whole tested side persists in a larger sector upon
displacing the target by a sufficiently high order. -/

noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} [l.NeBot] {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {A B C p q : ℝ} {i : Fin (n+1)} {y : ι → ℝ}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ}
  {P U : L.TargetFamily m B (Y := ι → ℂ)} {Q : β → Gaussian.Request ι d}
  (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ w in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ w) = conj (bg i w))
include h ht hg

omit [l.NeBot] in
lemma TargetJets.sweep_shift {r : β → ℝ} {R : ℝ}
    (w : ι → ℂ) (hr : ∀ᶠ x in m,r x ≤ R*|(Q x).place.im|^(d+3)) :
    (P.reindex (discs.base (r := r))).Shift (P.sweep bg w r) d := by
  have hz := ht.height.congr' (h.place.mono fun _ he => congrArg Complex.im he)
  exact ⟨rfl,rfl,fun i => .of_forall fun p => congrFun (P.sweep_rate bg w r p i) _,
    hz.comp discs.base,fun j hj => h.sweep_cost ht hg w hr hj⟩

lemma TargetJets.compare_shift
    (ha : U.anchor = P.anchor) (hp : U.place = P.place)
    (hu : ∀ᶠ x in m,U.Reaches bg x (lift (Q x).center) (lift ((Q x).jets 0))) (k : ℕ)
    (he : (U.ord-P.ord) =O[m] (fun x => |(P.place x).im|^(k+3))) :
    P.Shift U k := by
  have hz := ht.height.congr' (h.place.mono fun _ he => congrArg Complex.im he)
  have hh : Tendsto (U.ord-P.ord) m (𝓝 0) := he.trans_tendsto (by simpa using hz.abs.pow (k+3))
  have hv := ht.target_limit.congr' h.target
  have hj : Tendsto U.ord m (𝓝 (lift y)) := by simpa using hh.add hv
  refine ⟨ha,hp,h.same_speed ha hp hu,hz,?_⟩
  intro j hj'
  obtain ⟨K,J,hJ,hK⟩ := ((hg _ hj').contDiffAt (n := 1)).exists_lipschitzOnWith
  refine IsBigO.trans ?_ he
  refine IsBigO.of_bound K ?_
  filter_upwards [h.reach,hu,hj.eventually hJ,hv.eventually hJ] with x hP hU h₁ h₂
  simpa only [hP.target _ hj',hU.target _ hj',dist_eq_norm,Pi.sub_apply] using hK.dist_le_mul _ h₁ _ h₂

include hs

theorem TargetJets.sweep_zone {r : β → ℝ} {R : ℝ}
    (w : ι → ℂ) (hr : ∀ᶠ x in m,r x ≤ R*|(Q x).place.im|^(d+3))
    (hA : 0 ≤ A) (hp : 2 ≤ p) (hq : p < q) (hd : p ≤ (d:ℝ))
    (hc : ∀ᶠ x in m,P.place x ∈ L.targetZone (P.anchor x) (P.background x) A B p i) :
    ∀ᶠ x in discs m r,P.place x.1 ∈ L.strictZone (P.anchor x.1) ((P.sweep bg w r).background x) A B q i := by
  obtain ⟨S⟩ := h.attains ht hg hs univ_mem
  exact (h.sweep_shift ht hg w hr).zone (S.reindex discs.base) hA hp hq hd (discs.base.eventually hc)

theorem TargetJets.sweep_active {r : β → ℝ} {R : ℝ}
    (w : ι → ℂ) (hr : ∀ᶠ x in m,r x ≤ R*|(Q x).place.im|^(d+3))
    (hA : 0 ≤ A) (hp : 2 ≤ p) (hq : p < q) (hd : p ≤ (d:ℝ))
    {e e' : ℝ} (he₀ : 0 ≤ e) (he₁ : e < e')
    (hc : ∀ᶠ x in m,P.place x ∈ L.targetActive (P.anchor x) (P.background x) A B p i e) :
    ∀ᶠ x in discs m r,P.place x.1 ∈ L.targetActive (P.anchor x.1) ((P.sweep bg w r).background x) A B q i e' := by
  obtain ⟨S⟩ := h.attains ht hg hs univ_mem
  exact (h.sweep_shift ht hg w hr).active (S.reindex discs.base) hA hp hq hd he₀ he₁ (discs.base.eventually hc)

theorem TargetJets.compare_zone
    (ha : U.anchor = P.anchor) (hp : U.place = P.place)
    (hu : ∀ᶠ x in m,U.Reaches bg x (lift (Q x).center) (lift ((Q x).jets 0))) (k : ℕ)
    (he : (U.ord-P.ord) =O[m] (fun x => |(P.place x).im|^(k+3)))
    (hA : 0 ≤ A) (hp' : 2 ≤ p) (hq : p < q) (hd : p ≤ (k:ℝ))
    (hc : ∀ᶠ x in m,P.place x ∈ L.targetZone (P.anchor x) (P.background x) A B p i) :
    ∀ᶠ x in m,U.place x ∈ L.strictZone (U.anchor x) (U.background x) A B q i := by
  obtain ⟨S⟩ := h.attains ht hg hs univ_mem
  exact (h.compare_shift ht hg ha hp hu k he).zone S hA hp' hq hd hc

theorem TargetJets.compare_active
    (ha : U.anchor = P.anchor) (hp : U.place = P.place)
    (hu : ∀ᶠ x in m,U.Reaches bg x (lift (Q x).center) (lift ((Q x).jets 0))) (k : ℕ)
    (he : (U.ord-P.ord) =O[m] (fun x => |(P.place x).im|^(k+3)))
    (hA : 0 ≤ A) (hp' : 2 ≤ p) (hq : p < q) (hd : p ≤ (k:ℝ))
    {e e' : ℝ} (he₀ : 0 ≤ e) (he₁ : e < e')
    (hc : ∀ᶠ x in m,P.place x ∈ L.targetActive (P.anchor x) (P.background x) A B p i e) :
    ∀ᶠ x in m,U.place x ∈ L.targetActive (U.anchor x) (U.background x) A B q i e' := by
  obtain ⟨S⟩ := h.attains ht hg hs univ_mem
  exact (h.compare_shift ht hg ha hp hu k he).active S hA hp' hq hd he₀ he₁ hc

end Hilbert16.Flags.Layout.TargetFamily
