module

public import Hilbert16.Insertion.First.Ready
public import Hilbert16.Insertion.AdjustedReplay

@[expose] public section

/-! Exact placements give the hypotheses for simultaneous
replay at the scale chosen before activation. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion

theorem Sharp.relative {N : HitFloor} {u : ℕ → ℝ}
    (h : Tendsto (fun i => u i / N.r i) atTop (𝓝 1)) : Sharp atTop (clock N) 1 u := by
  have ht := time N
  have hv := Floor.sharp_clock N
  have he := h.eventually_ne one_ne_zero
  have hb := Implicit.Rate.bounded ht (h.norm.eventually_le_const (lt_add_one _))
  have hi := Implicit.Rate.bounded ht ((h.inv₀ one_ne_zero).norm.eventually_le_const (lt_add_one _))
  refine ⟨he.mono fun _ hi => (div_ne_zero_iff.mp hi).1,?_,?_⟩
  · have hg := hb.product hv.rate (v := u) (by
      filter_upwards [N.pos] with i hp
      rw [← norm_mul,div_mul_cancel₀ _ hp.ne'])
    simpa only [zero_add] using hg
  have hg := hi.product hv.inverse (v := u⁻¹) (by
    filter_upwards [N.pos] with i hp
    rw [Pi.inv_apply,Pi.inv_apply,← norm_mul,← mul_inv,div_mul_cancel₀ _ hp.ne'])
  simpa only [zero_add] using hg

end Hilbert16.Insertion

namespace Hilbert16.Insertion.Vertex.Centre.Placement
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    {C : X.Centre F A m} {B : Vertex K} {T : B.fields} {L : HitFloor}
    {v : View C.lower {C.C.H} B L T} {s : v.Surface} {t : C.Raised (input_goes v)}
    {r : Trials v s t} {σ τ : ℕ → ℕ} {hσ : StrictMono σ} {N : HitFloor}
    {n k : ℕ} (P : Placement r hσ τ N n k)

variable (S : P.start.Return)

abbrev refHits := B.box.atHit ∘ τ ∘ S.index
abbrev locations := input v ∘ τ ∘ S.index

theorem rest_hit : S.setup.project ∘ S.Y.box.atHit =ᶠ[atTop] P.p ∘ S.index :=
  (P.outer_hit S).mono fun _ hi => congrArg Prod.fst hi

theorem shifted : Implicit.Rate atTop (clock (P.budget S)) k (fun i => P.locations S i - S.setup.project (S.Y.box.atHit i)) := by
  intro b hb
  filter_upwards [P.rest_hit S,S.index_inc.tendsto_atTop.eventually P.location,weight (P.budget S) k,
    (time (P.budget S)).eventually_ge_atTop 0] with i h₁ h₂ h₃ h₄
  change ‖input v (τ (S.index i)) - (S.setup.project ∘ S.Y.box.atHit) i‖ ≤ _
  rw [h₁,norm_sub_rev]
  exact h₂.trans (h₃.symm.le.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hb.le) h₄)))

theorem adjusted (hτ : Tendsto τ atTop atTop)
    (hi : ∀ᶠ i in atTop, v.address (B.box.atHit (τ i)) = A.rest.atHit (σ i))
    {M : ℝ} (hm : ∀ᶠ i in atTop, |C.site.w (σ i)| ≤ M * N.r i) (ha : P.Accurate S) :
    C.Adjusted (input_goes v) t S.setup (P.budget S) S.p (P.locations S) k := by
  have hs := S.index_inc.tendsto_atTop
  have he : pivot t ∘ S.p = S.height := by rw [C.raised_pivot]; rfl
  refine ⟨S.onto,S.split (input_goes v),S.arrives,S.presence,?_,?_,?_,(input_goes v).comp (hτ.comp hs),?_,P.shifted S,?_⟩
  · intro b
    obtain ⟨a,hb⟩ := S.factor_exact b
    exact (JointFactor.weight a).congr (hb.symm.filter_mono S.Y.box.ranges_le_nearby)
  · refine ⟨M,?_⟩
    filter_upwards [P.outer_hit S,hs.eventually hm] with i hj hm
    change |(pivot t ∘ S.p) _| ≤ _
    rw [he,show S.height _ = _ from congrArg Prod.snd hj]
    exact hm
  · rw [he]
    exact S.height_rates S.Y.box.hits (time _) (Sharp.relative ha)
  · filter_upwards [hs.eventually hi,hs.eventually P.original,P.rest_hit S] with i hi hj hh
    exact (congrArg Prod.fst (hi.trans hj.symm)).trans (congrArg (v.W.project ∘ Prod.fst) hh.symm)
  obtain ⟨b,hb⟩ := P.small
  refine ⟨b,?_⟩
  filter_upwards [S.anchor,hs.eventually hb] with i hi hb
  rw [hi]
  exact hb
end Hilbert16.Insertion.Vertex.Centre.Placement

