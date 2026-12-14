module

public import Hilbert16.Flags.PreScale

@[expose] public section

/-! Stability of the leading normalization under a regular
change of the bounded parts of the logarithmic relations. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Elimination Complexify Box.GermRing
variable {α : Type} {D : System α} {B : Box} {b : Fin (D.n+1)}
section
variable {H : StateGraph D B} {y : B.Y}

lemma PrefixDecay.offsets {F : B.X × B.Y → Space D.f}
    (he : Prod.fst ∘ F =ᶠ[B.free ×ˢ 𝓝 y] Prod.fst ∘ H.push)
    (hb : ∀ i,D.M.dep i → H.PrefixDecay b y (D.bg i ∘ Prod.snd ∘ F - D.bg i ∘ H.state))
    (i : Fin (D.n+1)) (hi' : i ≤ b.rev) : H.PrefixDecay b y (D.node i ∘ F - H.W.Z i.rev) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases hi : D.M.dep i
    · have hu (j) : H.PrefixDecay b y (D.M.coeff i j • (D.node j ∘ F - H.W.Z j.rev)) := by
        by_cases hj : D.M.coeff i j = 0
        · rw [hj,zero_smul]; exact OffsetDecay.zero
        have hk := (D.M.coeff_le_child hj).trans_lt (D.M.child_lt hi)
        exact OffsetDecay.smul (ih _ hk (hk.le.trans hi')) _
      have hv := (OffsetDecay.sum Finset.univ fun j _ => hu j).add (hb i hi)
      refine (hv.exp.scale ⟨i,hi,hi'⟩).congr (.of_forall fun w => ?_)
      simp only [prefixLevel,W,System.W,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,comp_apply,Fin.rev_rev,
        Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sub,Finset.sum_sub_distrib,D.dependent hi,push,
        mul_one,← Real.exp_add]
      congr 2
      ring
    refine OffsetDecay.zero.congr (he.mono fun w hw => ?_)
    simp only [W,System.W,Pi.sub_apply,comp_apply,Fin.rev_rev,D.free_node hi,Pi.zero_apply]
    exact (sub_eq_zero.mpr (congrFun hw _)).symm

end

variable {G : StateGraph D B} {A : B.Axis} {H I : StateGraph D A.rest} {a u : A.rest.Scalar}
  {K : B.Scalar} {c : Fin (D.n+1) → ℝ} {bg : Fin (D.n+1) → ComplexSpace A.rest.Y → ℂ}
  (h : G.AxisCosts A c) (ha : G.Frozen H a) (hu : A.RootGraph K u)
  (he : I.push =ᶠ[A.rest.nearby] G.push ∘ A.plan u)

include h ha hu he
lemma AxisCosts.log_change : ∀ᶠ w in A.rest.nearby,∀ i,D.M.dep i →
    D.bg i (I.state w) - D.bg i (H.state w) = c i * (u w - a w) := by
  apply eventually_all.mpr
  intro i
  by_cases hi : D.M.dep i
  swap
  · exact .of_forall fun _ h => (hi h).elim
  obtain ⟨s,hs⟩ := h i hi
  filter_upwards [he,ha.state,hu.nearby.eventually hs,(plan_ambient ha.limit).eventually hs] with w hI hH hu ha _
  have hI := congrArg (D.bg i ∘ Prod.snd) hI
  have hH := congrArg (D.bg i ∘ Prod.snd) hH
  change D.bg i (I.state w) = D.bg i (G.state (A.plan u w)) at hI
  change D.bg i (H.state w) = D.bg i (G.state (A.plan a w)) at hH
  rw [hI,hH,hu,ha]
  simp only [Box.Axis.plan,coords_put]
  ring

lemma AxisCosts.prefix_decay (hh : H.Linked bg) (P : H.W.First (u-a)) (hp : D.starts b P.order) :
    ∀ᶠ y in 𝓝 A.b,∀ i ≤ b.rev,H.PrefixDecay b y (I.W.Z i.rev-H.W.Z i.rev) := by
  have hf : Prod.fst ∘ I.push =ᶠ[A.rest.nearby] Prod.fst ∘ H.push :=
    (he.fun_comp Prod.fst).trans (ha.state.fun_comp Prod.fst).symm
  filter_upwards [hh.prefix_first P hp,Box.ordinary_near (hf.filter_mono A.rest.ranges_le_nearby),
    Box.ordinary_near ((h.log_change ha hu he).filter_mono A.rest.ranges_le_nearby)] with y hh hf hc i hi
  have ho i (hi : D.M.dep i) : H.PrefixDecay b y (D.bg i ∘ Prod.snd ∘ I.push - D.bg i ∘ H.state) :=
    (OffsetDecay.smul hh (c i)).congr (hc.mono fun _ ht => (ht _ hi).symm)
  simpa only [W,System.W,Fin.rev_rev] using PrefixDecay.offsets hf ho i hi

theorem AxisCosts.move_order (hh : H.Linked bg) (P : H.W.First (u-a)) (hp : 0 < P.order)
    {f : A.rest.Scalar} (Q : H.W.First f) (hq : ∀ j, ofLex Q.order j ≠ 0 →
      ∃ k ≤ j,ofLex P.order k ≠ 0) :
    ∃ R : I.W.First f,R.order = Q.order ∧ R.coeff = Q.coeff := by
  obtain ⟨b,hb⟩ := System.starts.exists_of_pos hp
  have ht := h.prefix_decay ha hu he hh P hb
  refine ⟨⟨Q.order,Q.coeff,Q.analytic,Q.nonzero,?_⟩,rfl,rfl⟩
  filter_upwards [Q.limit,ht] with y hy ht
  let l := A.rest.free ×ˢ 𝓝 y
  have he (i) : Tendsto (ofLex Q.order i • (I.W.Z i - H.W.Z i)) l (𝓝 0) := by
    by_cases hi : ofLex Q.order i = 0
    · rw [hi,zero_smul];exact tendsto_const_nhds
    obtain ⟨j,hj,hj'⟩ := hq i hi
    have hk : b ≤ j := le_of_not_gt fun hv => hj' (hb.2 _ hv)
    have hh := OffsetDecay.limit (ht i.rev (Fin.rev_le_rev.mpr (hk.trans hj)))
    rw [Fin.rev_rev] at hh
    have hv := hh.const_smul (ofLex Q.order i)
    rw [smul_zero] at hv
    exact hv
  have hc : Tendsto (I.W.charge Q.order - H.W.charge Q.order) l (𝓝 0) := by
    have h := tendsto_finsetSum Finset.univ (fun i _ => he i)
    simp only [Finset.sum_const_zero] at h
    refine h.congr' (.of_forall fun w => ?_)
    simp only [Scales.charge,Pi.smul_apply,Pi.sub_apply,Finset.sum_apply,smul_sub,Finset.sum_sub_distrib]
  have hu := hy.mul (Real.continuous_exp.continuousAt.tendsto.comp hc)
  rw [Real.exp_zero,mul_one] at hu
  refine hu.congr' (.of_forall fun w => ?_)
  change f w / Real.exp (-H.W.charge Q.order w) * Real.exp (I.W.charge Q.order w-H.W.charge Q.order w)
    = f w / Real.exp (-I.W.charge Q.order w)
  rw [Real.exp_sub,Real.exp_neg,Real.exp_neg]
  field_simp

end Hilbert16.Insertion.StateGraph

namespace Hilbert16.Insertion.StateGraph
open Flags Layout Elimination Complexify Box.GermRing
variable {α : Type} {D : System α} {B : Box} {G H₀ : StateGraph D B} {A : B.Axis}
  {I : StateGraph D A.rest} {u : A.rest.Scalar} {K : B.Scalar} {bg₀ : Fin (D.n+1) → ComplexSpace B.Y → ℂ}

theorem AxisCosts.first_alternative {c} (hc : G.AxisCosts A c) (h : G.AffineAxis A) (hh : G.Approximates H₀ bg₀)
    (hK : K ∈ G.chart.mobile.full) (hu : A.RootGraph K u) (he : I.push =ᶠ[A.rest.nearby] G.push ∘ A.plan u) :
    ∃ (v : A.E → ℝ) (H : StateGraph D A.rest) (bg : Fin (D.n+1) → ComplexSpace A.rest.Y → ℂ),
      AnalyticAt ℝ v A.b ∧ v A.b = A.t ∧ G.Frozen H (v ∘ Prod.snd) ∧ H.Linked bg ∧
      (I.Approximates H bg ∨ ∃ (P : H.W.First (K ∘ A.plan (v ∘ Prod.snd))) (R : I.W.First (u - v ∘ Prod.snd)),
        R.order = P.order ∧ 0 < P.order ∧ ∃ s,D.changes c s ∧ P.order ≤ D.cost s) := by
  obtain ⟨v,H,bg,hv,ht,hf,hl,hp⟩ := hc.residual_alternative h hh hK hu he
  refine ⟨v,H,bg,hv,ht,hf,hl,?_⟩
  rcases hp with hp|⟨P,hp,hs⟩
  · exact .inl hp
  have hd := hh.linked.probe.presented_differentiated (hh.ring_le (Box.GermRing.jet hK 1 A.dir))
  obtain ⟨d,hd,hg⟩ := hd.bounded (Box.bounded_of_limit hu.simple.choose_spec.2)
  obtain ⟨Q,hQ⟩ := hu.displacement_first ((Box.GermRing.analytic hK).filter_mono B.ranges_le_nearby)
    hv ht hd hg.ordinary P hp
  obtain ⟨R,hR,_⟩ := hc.move_order hf hu he hl Q (hQ.symm ▸ hp) Q (fun j h => ⟨j,le_rfl,h⟩)
  exact .inr ⟨P,R,hR.trans hQ,hp,hs⟩

end Hilbert16.Insertion.StateGraph


